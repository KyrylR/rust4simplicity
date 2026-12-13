// SPDX-License-Identifier: MIT OR Apache-2.0

//! Serialization of Policy as Simplicity

use crate::jet::Elements as E;
use crate::node::{CoreConstructible, WitnessConstructible};
use crate::value::Word;
use crate::{FailEntropy, ToXOnlyPubkey, types};

fn comp<'b, N: CoreConstructible<'b>>(l: &N, r: &N) -> N {
    N::comp(l, r).expect("consistent types")
}

fn pair<'b, N: CoreConstructible<'b>>(l: &N, r: &N) -> N {
    N::pair(l, r).expect("consistent types")
}

fn verify_eq<'b, N: CoreConstructible<'b>>(a: &N, b: &N, eq: E) -> N {
    let ctx = a.inference_context();
    comp(
        &comp(&pair(a, b), &N::jet(ctx, &eq)),
        &N::jet(ctx, &E::Verify),
    )
}

pub fn key<'b, Pk: ToXOnlyPubkey, N, W>(ctx: &types::Context<'b>, key: &Pk, witness: W) -> N
where
    N: CoreConstructible<'b> + WitnessConstructible<'b, W>,
{
    let pk = N::const_word(ctx, Word::u256(key.to_x_only_pubkey().serialize()));
    let args = pair(
        &pair(&pk, &N::jet(ctx, &E::SigAllHash)),
        &N::witness(ctx, witness),
    );
    comp(&args, &N::jet(ctx, &E::Bip0340Verify))
}

pub fn after<'b, N: CoreConstructible<'b>>(ctx: &types::Context<'b>, n: u32) -> N {
    if elements::locktime::Height::from_consensus(n).is_err() {
        return N::fail(ctx, FailEntropy::ZERO);
    }
    comp(
        &N::const_word(ctx, Word::u32(n)),
        &N::jet(ctx, &E::CheckLockHeight),
    )
}

pub fn older<'b, N: CoreConstructible<'b>>(ctx: &types::Context<'b>, n: u16) -> N {
    comp(
        &N::const_word(ctx, Word::u16(n)),
        &N::jet(ctx, &E::BrokenDoNotUseCheckLockDistance),
    )
}

pub fn sha256<'b, Pk: ToXOnlyPubkey, N, W>(
    ctx: &types::Context<'b>,
    hash: &Pk::Sha256,
    witness: W,
) -> N
where
    N: CoreConstructible<'b> + WitnessConstructible<'b, W>,
{
    use bitcoin_miniscript::bitcoin::hashes::Hash as _;
    let expected = N::const_word(ctx, Word::u256(Pk::to_sha256(hash).to_byte_array()));
    let init = pair(&N::jet(ctx, &E::Sha256Ctx8Init), &N::witness(ctx, witness));
    let computed = comp(
        &comp(&init, &N::jet(ctx, &E::Sha256Ctx8Add32)),
        &N::jet(ctx, &E::Sha256Ctx8Finalize),
    );
    verify_eq(&expected, &computed, E::Eq256)
}

pub fn or<'b, N, W>(left: &N, right: &N, witness_bit: W) -> N
where
    N: CoreConstructible<'b> + WitnessConstructible<'b, W>,
{
    let ctx = left.inference_context();
    assert_eq!(
        ctx,
        right.inference_context(),
        "cannot compose policy fragments with different type inference contexts"
    );
    let sel = pair(&N::witness(ctx, witness_bit), &N::unit(ctx));
    comp(
        &sel,
        &N::case(&N::drop_(left), &N::drop_(right)).expect("consistent types"),
    )
}

/// Check that `1 <= n <= u32::MAX` and `k <= n` so the generated `add_32` sum
/// cannot overflow `u32`.
pub(super) fn threshold_k(k: usize, n: usize) -> Option<u32> {
    let (k, n) = (u32::try_from(k).ok()?, u32::try_from(n).ok()?);
    (n != 0 && k <= n).then_some(k)
}

pub fn threshold<'b, N, W: Clone>(k: u32, subs: &[N], witness_bits: &[W]) -> N
where
    N: CoreConstructible<'b> + WitnessConstructible<'b, W>,
{
    let sum = subs
        .iter()
        .zip(witness_bits)
        .map(|(sub, wit)| {
            let ctx = sub.inference_context();
            let one = comp(sub, &N::const_word(ctx, Word::u32(1)));
            or(&N::const_word(ctx, Word::u32(0)), &one, wit.clone())
        })
        .reduce(|acc, s| {
            let ctx = acc.inference_context();
            assert_eq!(
                ctx,
                s.inference_context(),
                "cannot compose policy fragments with different type inference contexts"
            );
            comp(
                &comp(&pair(&acc, &s), &N::jet(ctx, &E::Add32)),
                &N::drop_(&N::iden(ctx)),
            )
        })
        .expect("cannot have empty threshold");
    verify_eq(
        &N::const_word(sum.inference_context(), Word::u32(k)),
        &sum,
        E::Eq32,
    )
}

#[cfg(test)]
mod tests {
    use crate::jet::elements::ElementsEnv;
    use crate::node::SimpleFinalizer;
    use crate::policy::Policy;
    use crate::{BitMachine, CommitNode, FailEntropy, Value};
    use bitcoin_miniscript::bitcoin::hashes::{Hash, sha256};
    use elements::{bitcoin::key::XOnlyPublicKey, locktime::Height, secp256k1_zkp};
    use std::sync::Arc;

    type P = Policy<XOnlyPublicKey>;

    fn ok(c: &CommitNode, wit: Vec<Value>, env: &ElementsEnv<elements::Transaction>) -> bool {
        let fin = c
            .finalize(&mut SimpleFinalizer::new(wit.into_iter()))
            .unwrap();
        BitMachine::for_program(&fin)
            .is_ok_and(|mut m| m.exec(&fin, env).is_ok_and(|o| o == Value::unit()))
    }

    #[test]
    fn execute_leaf_and_timelock_policies() {
        let env = ElementsEnv::dummy();
        assert!(!ok(
            &P::Unsatisfiable(FailEntropy::ZERO).commit(),
            vec![],
            &env
        ));
        assert!(ok(&P::Trivial.commit(), vec![], &env));

        let secp = secp256k1_zkp::Secp256k1::new();
        let kp = secp256k1_zkp::Keypair::new(&secp, &mut secp256k1_zkp::rand::rngs::OsRng);
        let msg = secp256k1_zkp::Message::from_digest(env.c_tx_env().sighash_all().to_byte_array());
        let sig = kp.sign_schnorr(msg);
        assert!(ok(
            &P::Key(kp.x_only_public_key().0).commit(),
            vec![Value::u512(sig.serialize())],
            &env
        ));

        let h_env = ElementsEnv::dummy_with(
            elements::LockTime::Blocks(Height::from_consensus(42).unwrap()),
            elements::Sequence::ZERO,
        );
        let s_env = ElementsEnv::dummy_with(
            elements::LockTime::ZERO,
            elements::Sequence::from_consensus(42),
        );
        for (n, pass) in [(41, true), (42, true), (43, false)] {
            assert_eq!(ok(&P::After(n).commit(), vec![], &h_env), pass);
            assert_eq!(ok(&P::Older(n as u16).commit(), vec![], &s_env), pass);
        }
    }

    #[test]
    fn execute_hash_and_combinator_policies() {
        let env = ElementsEnv::dummy();
        let (p0, p1, p2, z) = ([1; 32], [2; 32], [3; 32], [0; 32]);
        let [h0, h1, h2] = [p0, p1, p2].map(|p| sha256::Hash::hash(&p));
        let (u, b) = (Value::u256, Value::u1);
        let and = |l, r| P::And {
            left: Arc::new(l),
            right: Arc::new(r),
        };
        let or = |l, r| P::Or {
            left: Arc::new(l),
            right: Arc::new(r),
        };

        for (pol, cases) in [
            (
                P::Sha256(h0),
                vec![(vec![u(p0)], true), (vec![u(z)], false)],
            ),
            (
                and(P::Sha256(h0), P::Sha256(h1)),
                vec![
                    (vec![u(p0), u(p1)], true),
                    (vec![u(p0), u(z)], false),
                    (vec![u(z), u(p1)], false),
                ],
            ),
            (
                and(P::Sha256(h0), P::Trivial),
                vec![(vec![u(p0)], true), (vec![u(z)], false)],
            ),
            (
                or(P::Sha256(h0), P::Sha256(h1)),
                vec![
                    (vec![b(0), u(p0), u(z)], true),
                    (vec![b(1), u(z), u(p1)], true),
                    (vec![b(0), u(z), u(p1)], false),
                    (vec![b(1), u(p0), u(z)], false),
                ],
            ),
            (
                P::Threshold(2, vec![P::Sha256(h0), P::Sha256(h1), P::Sha256(h2)]),
                vec![
                    (vec![b(1), u(p0), b(1), u(p1), b(0), u(z)], true),
                    (vec![b(1), u(p0), b(0), u(z), b(1), u(p2)], true),
                    (vec![b(0), u(z), b(1), u(p1), b(1), u(p2)], true),
                    (vec![b(1), u(p0), b(1), u(p1), b(1), u(p2)], false),
                    (vec![b(1), u(p1), b(1), u(p0), b(0), u(z)], false),
                    (vec![b(1), u(p0), b(0), u(z), b(0), u(z)], false),
                ],
            ),
        ] {
            let c = pol.commit();
            for (wit, pass) in cases {
                assert_eq!(ok(&c, wit, &env), pass);
            }
        }
    }
}
