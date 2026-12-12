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

fn check_ctx<'a, 'b, N: CoreConstructible<'b>>(a: &'a N, b: &N) -> &'a types::Context<'b> {
    assert_eq!(
        a.inference_context(),
        b.inference_context(),
        "cannot compose policy fragments with different type inference contexts",
    );
    a.inference_context()
}

pub fn unsatisfiable<'b, N: CoreConstructible<'b>>(ctx: &types::Context<'b>, e: FailEntropy) -> N {
    N::fail(ctx, e)
}

pub fn trivial<'b, N: CoreConstructible<'b>>(ctx: &types::Context<'b>) -> N {
    N::unit(ctx)
}

pub fn key<'b, Pk, N, W>(ctx: &types::Context<'b>, key: &Pk, witness: W) -> N
where
    Pk: ToXOnlyPubkey,
    N: CoreConstructible<'b> + WitnessConstructible<'b, W>,
{
    let pk = N::const_word(ctx, Word::u256(key.to_x_only_pubkey().serialize()));
    let pk_msg = pair(&pk, &N::jet(ctx, &E::SigAllHash));
    let args = pair(&pk_msg, &N::witness(ctx, witness));
    comp(&args, &N::jet(ctx, &E::Bip0340Verify))
}

pub fn after<'b, N: CoreConstructible<'b>>(ctx: &types::Context<'b>, n: u32) -> N {
    if elements::locktime::Height::from_consensus(n).is_err() {
        return unsatisfiable(ctx, FailEntropy::ZERO);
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

pub fn compute_sha256<'b, N: CoreConstructible<'b>>(witness256: &N) -> N {
    let ctx = witness256.inference_context();
    let init = pair(&N::jet(ctx, &E::Sha256Ctx8Init), witness256);
    let added = comp(&init, &N::jet(ctx, &E::Sha256Ctx8Add32));
    comp(&added, &N::jet(ctx, &E::Sha256Ctx8Finalize))
}

pub fn verify_bexp<'b, N: CoreConstructible<'b>>(input: &N, bexp: &N) -> N {
    let ctx = check_ctx(input, bexp);
    comp(&comp(input, bexp), &N::jet(ctx, &E::Verify))
}

pub fn sha256<'b, Pk, N, W>(ctx: &types::Context<'b>, hash: &Pk::Sha256, witness: W) -> N
where
    Pk: ToXOnlyPubkey,
    N: CoreConstructible<'b> + WitnessConstructible<'b, W>,
{
    use bitcoin_miniscript::bitcoin::hashes::Hash as _;
    let expected = N::const_word(ctx, Word::u256(Pk::to_sha256(hash).to_byte_array()));
    let computed = compute_sha256(&N::witness(ctx, witness));
    verify_bexp(&pair(&expected, &computed), &N::jet(ctx, &E::Eq256))
}

pub fn and<'b, N: CoreConstructible<'b>>(left: &N, right: &N) -> N {
    comp(left, right)
}

pub fn selector<'b, N, W>(ctx: &types::Context<'b>, witness_bit: W) -> N
where
    N: CoreConstructible<'b> + WitnessConstructible<'b, W>,
{
    pair(&N::witness(ctx, witness_bit), &N::unit(ctx))
}

pub fn or<'b, N, W>(left: &N, right: &N, witness_bit: W) -> N
where
    N: CoreConstructible<'b> + WitnessConstructible<'b, W>,
{
    let ctx = check_ctx(left, right);
    let branch = N::case(&N::drop_(left), &N::drop_(right)).expect("consistent types");
    comp(&selector(ctx, witness_bit), &branch)
}

/// child: 1 → 1; summand(child): 1 → 2^32
pub fn thresh_summand<'b, N, W>(child: &N, witness_bit: W) -> N
where
    N: CoreConstructible<'b> + WitnessConstructible<'b, W>,
{
    let ctx = child.inference_context();
    let zero = N::const_word(ctx, Word::u32(0));
    let one = comp(child, &N::const_word(ctx, Word::u32(1)));
    or(&zero, &one, witness_bit)
}

/// acc: 1 → 2^32, summand: 1 → 2^32; add(sum, summand): 1 → 2^32
pub fn thresh_add<'b, N: CoreConstructible<'b>>(sum: &N, summand: &N) -> N {
    let ctx = check_ctx(sum, summand);
    let full = comp(&pair(sum, summand), &N::jet(ctx, &E::Add32));
    // Discard the overflow bit.
    // FIXME: enforce that sum of weights is less than 2^32
    comp(&full, &N::drop_(&N::iden(ctx)))
}

/// verify(sum): 1 → 1
pub fn thresh_verify<'b, N: CoreConstructible<'b>>(sum: &N, k: u32) -> N {
    let ctx = sum.inference_context();
    verify_bexp(
        &pair(&N::const_word(ctx, Word::u32(k)), sum),
        &N::jet(ctx, &E::Eq32),
    )
}

pub(super) fn threshold_k(k: usize, n: usize) -> Option<u32> {
    let (k, n) = (u32::try_from(k).ok()?, u32::try_from(n).ok()?);
    (n != 0 && k <= n).then_some(k)
}

pub fn threshold<'brand, N, W>(k: u32, subs: &[N], witness_bits: &[W]) -> N
where
    N: CoreConstructible<'brand> + WitnessConstructible<'brand, W>,
    W: Clone,
{
    let sum = subs
        .iter()
        .zip(witness_bits)
        .map(|(sub, wit)| thresh_summand(sub, wit.clone()))
        .reduce(|acc, s| thresh_add(&acc, &s))
        .expect("cannot have empty threshold");
    thresh_verify(&sum, k)
}

#[cfg(test)]
mod tests {
    use crate::jet::elements::ElementsEnv;
    use crate::node::SimpleFinalizer;
    use crate::policy::Policy;
    use crate::{BitMachine, CommitNode, FailEntropy, Value};
    use bitcoin_miniscript::bitcoin::hashes::{Hash, sha256};
    use elements::bitcoin::key::XOnlyPublicKey;
    use elements::locktime::Height;
    use elements::secp256k1_zkp;
    use std::sync::Arc;

    fn compile(
        policy: Policy<XOnlyPublicKey>,
    ) -> (Arc<CommitNode>, ElementsEnv<elements::Transaction>) {
        let commit = policy.commit();
        let env = ElementsEnv::dummy();

        (commit, env)
    }

    fn execute_successful(
        commit: &CommitNode,
        witness: Vec<Value>,
        env: &ElementsEnv<elements::Transaction>,
    ) -> bool {
        let finalized = commit
            .finalize(&mut SimpleFinalizer::new(witness.into_iter()))
            .expect("finalize");
        let mut mac = match BitMachine::for_program(&finalized) {
            Ok(mac) => mac,
            Err(_) => return false,
        };

        match mac.exec(&finalized, env) {
            Ok(output) => output == Value::unit(),
            Err(_) => false,
        }
    }

    #[test]
    fn execute_unsatisfiable() {
        let (commit, env) = compile(Policy::Unsatisfiable(FailEntropy::ZERO));
        assert!(!execute_successful(&commit, vec![], &env));
    }

    #[test]
    fn execute_trivial() {
        let (commit, env) = compile(Policy::Trivial);
        assert!(execute_successful(&commit, vec![], &env));
    }

    #[test]
    fn execute_pk() {
        let env = ElementsEnv::dummy();

        let sighash = env.c_tx_env().sighash_all();
        let secp = secp256k1_zkp::Secp256k1::new();
        let keypair = secp256k1_zkp::Keypair::new(&secp, &mut secp256k1_zkp::rand::rngs::OsRng);
        let message = secp256k1_zkp::Message::from_digest(sighash.to_byte_array());
        let signature = keypair.sign_schnorr(message);

        let (xonly, _) = keypair.x_only_public_key();
        let commit = Policy::Key(xonly).commit();

        assert!(execute_successful(
            &commit,
            vec![Value::u512(signature.serialize())],
            &env
        ));
    }

    #[test]
    fn execute_after() {
        let height = Height::from_consensus(42).unwrap();
        let env =
            ElementsEnv::dummy_with(elements::LockTime::Blocks(height), elements::Sequence::ZERO);

        let commit = Policy::<XOnlyPublicKey>::After(41).commit();
        assert!(execute_successful(&commit, vec![], &env));

        let commit = Policy::<XOnlyPublicKey>::After(42).commit();
        assert!(execute_successful(&commit, vec![], &env));

        let commit = Policy::<XOnlyPublicKey>::After(43).commit();
        assert!(!execute_successful(&commit, vec![], &env));
    }

    #[test]
    fn execute_older() {
        let env = ElementsEnv::dummy_with(
            elements::LockTime::ZERO,
            elements::Sequence::from_consensus(42),
        );

        let commit = Policy::<XOnlyPublicKey>::Older(41).commit();
        assert!(execute_successful(&commit, vec![], &env));

        let commit = Policy::<XOnlyPublicKey>::Older(42).commit();
        assert!(execute_successful(&commit, vec![], &env));

        let commit = Policy::<XOnlyPublicKey>::Older(43).commit();
        assert!(!execute_successful(&commit, vec![], &env));
    }

    #[test]
    fn execute_sha256() {
        let preimage = [1; 32];
        let image = sha256::Hash::hash(&preimage);
        let (commit, env) = compile(Policy::Sha256(image));

        let valid_witness = vec![Value::u256(preimage)];
        assert!(execute_successful(&commit, valid_witness, &env));

        let invalid_witness = vec![Value::u256([0; 32])];
        assert!(!execute_successful(&commit, invalid_witness, &env));
    }

    #[test]
    fn execute_and() {
        let preimage0 = [1; 32];
        let image0 = sha256::Hash::hash(&preimage0);
        let preimage1 = [2; 32];
        let image1 = sha256::Hash::hash(&preimage1);

        let (commit, env) = compile(Policy::And {
            left: Arc::new(Policy::Sha256(image0)),
            right: Arc::new(Policy::Sha256(image1)),
        });

        let valid_witness = vec![Value::u256(preimage0), Value::u256(preimage1)];
        assert!(execute_successful(&commit, valid_witness, &env));

        let invalid_witness = vec![Value::u256(preimage0), Value::u256([0; 32])];
        assert!(!execute_successful(&commit, invalid_witness, &env));

        let invalid_witness = vec![Value::u256([0; 32]), Value::u256(preimage1)];
        assert!(!execute_successful(&commit, invalid_witness, &env));
    }

    #[test]
    fn execute_and_true() {
        let preimage0 = [1; 32];
        let image0 = sha256::Hash::hash(&preimage0);

        let (commit, env) = compile(Policy::And {
            left: Arc::new(Policy::Sha256(image0)),
            right: Arc::new(Policy::Trivial),
        });

        let valid_witness = vec![Value::u256(preimage0)];
        assert!(execute_successful(&commit, valid_witness, &env));

        let invalid_witness = vec![Value::u256([0; 32])];
        assert!(!execute_successful(&commit, invalid_witness, &env));
    }

    #[test]
    fn execute_or() {
        let preimage0 = [1; 32];
        let image0 = sha256::Hash::hash(&preimage0);
        let preimage1 = [2; 32];
        let image1 = sha256::Hash::hash(&preimage1);

        let (commit, env) = compile(Policy::Or {
            left: Arc::new(Policy::Sha256(image0)),
            right: Arc::new(Policy::Sha256(image1)),
        });

        let valid_witness = vec![Value::u1(0), Value::u256(preimage0), Value::u256([0; 32])];
        assert!(execute_successful(&commit, valid_witness, &env));
        let valid_witness = vec![Value::u1(1), Value::u256([0; 32]), Value::u256(preimage1)];
        assert!(execute_successful(&commit, valid_witness, &env));

        let invalid_witness = vec![Value::u1(0), Value::u256([0; 32]), Value::u256(preimage1)];
        assert!(!execute_successful(&commit, invalid_witness, &env));
        let invalid_witness = vec![Value::u1(1), Value::u256(preimage0), Value::u256([0; 32])];
        assert!(!execute_successful(&commit, invalid_witness, &env));
    }

    #[test]
    fn execute_threshold() {
        let preimage0 = [1; 32];
        let image0 = sha256::Hash::hash(&preimage0);
        let preimage1 = [2; 32];
        let image1 = sha256::Hash::hash(&preimage1);
        let preimage2 = [3; 32];
        let image2 = sha256::Hash::hash(&preimage2);

        let (commit, env) = compile(Policy::Threshold(
            2,
            vec![
                Policy::Sha256(image0),
                Policy::Sha256(image1),
                Policy::Sha256(image2),
            ],
        ));

        let valid_witness = vec![
            Value::u1(1),
            Value::u256(preimage0),
            Value::u1(1),
            Value::u256(preimage1),
            Value::u1(0),
            Value::u256([0; 32]),
        ];
        assert!(execute_successful(&commit, valid_witness, &env));

        let valid_witness = vec![
            Value::u1(1),
            Value::u256(preimage0),
            Value::u1(0),
            Value::u256([0; 32]),
            Value::u1(1),
            Value::u256(preimage2),
        ];
        assert!(execute_successful(&commit, valid_witness, &env));

        let valid_witness = vec![
            Value::u1(0),
            Value::u256([0; 32]),
            Value::u1(1),
            Value::u256(preimage1),
            Value::u1(1),
            Value::u256(preimage2),
        ];
        assert!(execute_successful(&commit, valid_witness, &env));

        let invalid_witness = vec![
            Value::u1(1),
            Value::u256(preimage0),
            Value::u1(1),
            Value::u256(preimage1),
            Value::u1(1),
            Value::u256(preimage2),
        ];
        assert!(!execute_successful(&commit, invalid_witness, &env));

        let invalid_witness = vec![
            Value::u1(1),
            Value::u256(preimage1),
            Value::u1(1),
            Value::u256(preimage0),
            Value::u1(0),
            Value::u256([0; 32]),
        ];
        assert!(!execute_successful(&commit, invalid_witness, &env));

        let invalid_witness = vec![
            Value::u1(1),
            Value::u256(preimage0),
            Value::u1(0),
            Value::u256([0; 32]),
            Value::u1(0),
            Value::u256([0; 32]),
        ];
        assert!(!execute_successful(&commit, invalid_witness, &env));
    }
}
