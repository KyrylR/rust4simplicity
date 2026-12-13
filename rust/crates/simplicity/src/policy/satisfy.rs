// SPDX-License-Identifier: MIT OR Apache-2.0

use std::borrow::Borrow;
use std::sync::Arc;

use elements::bitcoin;
use elements::locktime::Height;

use crate::analysis::Cost;
use crate::jet::elements::ElementsEnv;
use crate::node::{ConstructNode, CoreConstructible, Hiding, RedeemNode};
use crate::policy::{ToXOnlyPubkey, serialize};
use crate::{Cmr, Policy, Value, types};

/// A 32-byte SHA-256 preimage.
pub type Preimage32 = [u8; 32];

type SatResult<'brand> = Hiding<'brand, Arc<ConstructNode<'brand>>>;

/// Provide witnesses and check timelocks for a spending policy.
///
/// Implement the available lookups and checks along with [`Self::inference_context`].
/// By default, lookups return `None` and timelock checks return `false`.
pub trait Satisfier<'brand, Pk: ToXOnlyPubkey> {
    /// Look up a Schnorr signature for the program's `sighash_all` digest under this Taproot key.
    fn lookup_signature(&self, _: &Pk) -> Option<elements::SchnorrSig> {
        None
    }

    /// Look up the preimage of a SHA-256 hash.
    fn lookup_sha256(&self, _: &Pk::Sha256) -> Option<Preimage32> {
        None
    }

    /// Check whether the relative timelock is satisfied.
    fn check_older(&self, _: elements::Sequence) -> bool {
        false
    }

    /// Check whether the absolute timelock is satisfied.
    fn check_after(&self, _: elements::LockTime) -> bool {
        false
    }

    /// Return the shared type inference context for the policy and any assembly programs.
    fn inference_context(&self) -> &types::Context<'brand>;

    /// Look up an assembly program by CMR.
    ///
    /// Return `None` unless the program has enough witness data to run successfully on the Bit Machine.
    fn lookup_asm_program(&self, _: Cmr) -> Option<Arc<ConstructNode<'brand>>> {
        None
    }
}

impl<'brand, Pk: ToXOnlyPubkey> Satisfier<'brand, Pk>
    for (&types::Context<'brand>, elements::Sequence)
{
    fn inference_context(&self) -> &types::Context<'brand> {
        self.0
    }

    fn check_older(&self, n: elements::Sequence) -> bool {
        use elements::bitcoin::locktime::relative::LockTime::*;

        match (
            bitcoin::Sequence(n.0).to_relative_lock_time(),
            bitcoin::Sequence(self.1.0).to_relative_lock_time(),
        ) {
            (Some(Blocks(n)), Some(Blocks(lt))) => n <= lt,
            (Some(Time(n)), Some(Time(lt))) => n <= lt,
            _ => false,
        }
    }
}

impl<'brand, Pk: ToXOnlyPubkey> Satisfier<'brand, Pk>
    for (&types::Context<'brand>, elements::LockTime)
{
    fn inference_context(&self) -> &types::Context<'brand> {
        self.0
    }

    fn check_after(&self, n: elements::LockTime) -> bool {
        use elements::LockTime::*;

        match (n, self.1) {
            (Blocks(n), Blocks(lt)) => n <= lt,
            (Seconds(n), Seconds(lt)) => n <= lt,
            _ => false,
        }
    }
}

#[derive(Debug)]
pub enum SatisfierError {
    /// A satisfying witness for the policy could not be produced.
    Unsatisfiable,
    /// An assembly program failed to run on the Bit Machine.
    ///
    /// This can happen when the [`Satisfier::lookup_asm_program`] method is incorrectly implemented.
    AssemblyFailed(crate::bit_machine::ExecutionError),
}

impl<Pk: ToXOnlyPubkey> Policy<Pk> {
    /// Return the policy program with satisfying witness data.
    ///
    /// Pruning runs the program on the Bit Machine in the supplied transaction environment.
    pub fn satisfy<'brand, S: Satisfier<'brand, Pk>>(
        &self,
        satisfier: &S,
        env: &ElementsEnv<impl Borrow<elements::Transaction>>,
    ) -> Result<Arc<RedeemNode>, SatisfierError> {
        self.satisfy_internal(satisfier)
            .into_node()
            .ok_or(SatisfierError::Unsatisfiable)?
            .finalize_unpruned()
            .expect("serialization should be sound")
            .prune(env)
            .map_err(SatisfierError::AssemblyFailed)
    }

    fn satisfy_internal<'brand, S: Satisfier<'brand, Pk>>(
        &self,
        satisfier: &S,
    ) -> SatResult<'brand> {
        let ctx = satisfier.inference_context();

        match self {
            Self::Unsatisfiable(entropy) => SatResult::fail(ctx, *entropy).hide(),
            Self::Trivial => SatResult::unit(ctx),
            Self::Key(key) => {
                let sig = satisfier
                    .lookup_signature(key)
                    .map(|s| Value::u512(s.sig.serialize()));
                visible_if(sig.is_some(), serialize::key(ctx, key, sig))
            }
            Self::After(n) => {
                let satisfied = Height::from_consensus(*n)
                    .is_ok_and(|h| satisfier.check_after(elements::LockTime::Blocks(h)));
                visible_if(satisfied, serialize::after(ctx, *n))
            }
            Self::Older(n) => visible_if(
                satisfier.check_older(elements::Sequence((*n).into())),
                serialize::older(ctx, *n),
            ),
            Self::Sha256(hash) => {
                let pre = satisfier.lookup_sha256(hash).map(Value::u256);
                visible_if(pre.is_some(), serialize::sha256::<Pk, _, _>(ctx, hash, pre))
            }
            Self::And { left, right } => SatResult::comp(
                &left.satisfy_internal(satisfier),
                &right.satisfy_internal(satisfier),
            )
            .expect("consistent types"),
            Self::Or { left, right } => {
                let left = left.satisfy_internal(satisfier);
                let right = right.satisfy_internal(satisfier);
                let selector = Value::u1(prefer_right(&left, &right).into());
                serialize::or(&left, &right, Some(selector))
            }
            Self::Threshold(k, subs) => {
                let Some(k) = serialize::threshold_k(*k, subs.len()) else {
                    return SatResult::fail(ctx, crate::FailEntropy::ZERO).hide();
                };

                let branches: Vec<_> = subs.iter().map(|s| s.satisfy_internal(satisfier)).collect();
                satisfy_threshold(k, &branches)
            }
        }
    }
}

fn visible_if(satisfied: bool, branch: SatResult) -> SatResult {
    if satisfied { branch } else { branch.hide() }
}

fn branch_cost(node: &ConstructNode) -> Result<Cost, crate::FinalizeError> {
    Ok(node.finalize_unpruned()?.bounds().cost)
}

fn prefer_right(left: &SatResult, right: &SatResult) -> bool {
    match (left.as_node(), right.as_node()) {
        (Some(left), Some(right)) => {
            let left_cost = branch_cost(left).expect("serialization should be sound");
            let right_cost = branch_cost(right).expect("serialization should be sound");
            // Equal costs preserve policy order.
            left_cost > right_cost
        }
        (None, Some(_)) => true,
        (_, None) => false,
    }
}

fn satisfy_threshold<'brand>(k: u32, branches: &[SatResult<'brand>]) -> SatResult<'brand> {
    let mut ranked: Vec<_> = branches
        .iter()
        .enumerate()
        .map(|(index, branch)| {
            let cost = branch
                .as_node()
                .and_then(|node| branch_cost(node).ok())
                .unwrap_or(Cost::CONSENSUS_MAX);
            (cost, index)
        })
        .collect();

    // Break ties by index, then emit the selector bits in the original branch order.
    ranked.sort_unstable();
    let selected = Some(Value::u1(1));
    let mut bits = vec![Some(Value::u1(0)); branches.len()];
    let mut satisfied = true;

    for (_, index) in ranked.into_iter().take(k as usize) {
        bits[index] = selected.clone();
        satisfied &= branches[index].as_node().is_some();
    }

    visible_if(satisfied, serialize::threshold(k, branches, bits))
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use elements::bitcoin::hashes::{Hash, sha256};
    use elements::bitcoin::key::{Keypair, XOnlyPublicKey};
    use elements::secp256k1_zkp;

    use super::*;
    use crate::bit_encoding::BitCollector;
    use crate::dag::{DagLike, NoSharing};
    use crate::node::SimpleFinalizer;
    use crate::policy::test_utils::{P, and, or};
    use crate::{BitMachine, FailEntropy, SimplicityKey};

    struct PolicySatisfier<'a, 'brand, Pk: SimplicityKey> {
        context: types::Context<'brand>,
        preimages: HashMap<Pk::Sha256, Preimage32>,
        signatures: HashMap<Pk, elements::SchnorrSig>,
        assembly: HashMap<Cmr, Arc<ConstructNode<'brand>>>,
        tx: &'a elements::Transaction,
        index: usize,
    }

    impl<'brand, Pk: ToXOnlyPubkey> Satisfier<'brand, Pk> for PolicySatisfier<'_, 'brand, Pk> {
        fn inference_context(&self) -> &types::Context<'brand> {
            &self.context
        }

        fn lookup_signature(&self, pk: &Pk) -> Option<elements::SchnorrSig> {
            self.signatures.get(pk).copied()
        }

        fn lookup_sha256(&self, h: &Pk::Sha256) -> Option<Preimage32> {
            self.preimages.get(h).copied()
        }

        fn check_older(&self, seq: elements::Sequence) -> bool {
            Satisfier::<Pk>::check_older(&(&self.context, self.tx.input[self.index].sequence), seq)
        }

        fn check_after(&self, lt: elements::LockTime) -> bool {
            Satisfier::<Pk>::check_after(&(&self.context, self.tx.lock_time), lt)
        }

        fn lookup_asm_program(&self, cmr: Cmr) -> Option<Arc<ConstructNode<'brand>>> {
            self.assembly.get(&cmr).cloned()
        }
    }

    fn mk_sat<'tx, 'b, T: Borrow<elements::Transaction>>(
        context: types::Context<'b>,
        env: &'tx ElementsEnv<T>,
    ) -> PolicySatisfier<'tx, 'b, XOnlyPublicKey> {
        let preimages = (0..3u8)
            .map(|i| (sha256::Hash::hash(&[i; 32]), [i; 32]))
            .collect();

        let secp = secp256k1_zkp::Secp256k1::new();
        let mut rng = secp256k1_zkp::rand::rngs::ThreadRng::default();
        let msg = secp256k1_zkp::Message::from_digest(env.c_tx_env().sighash_all().to_byte_array());
        let signatures = (0..3)
            .map(|_| {
                let kp = Keypair::new(&secp, &mut rng);
                let sig = elements::SchnorrSig {
                    sig: kp.sign_schnorr(msg),
                    hash_ty: elements::SchnorrSighashType::All,
                };
                (kp.x_only_public_key().0, sig)
            })
            .collect();

        PolicySatisfier {
            context,
            preimages,
            signatures,
            assembly: HashMap::new(),
            tx: env.tx(),
            index: env.ix() as usize,
        }
    }

    fn exec<T: Borrow<elements::Transaction>>(p: &RedeemNode, e: &ElementsEnv<T>) -> bool {
        BitMachine::for_program(p).unwrap().exec(p, e).is_ok()
    }

    fn wits(p: &RedeemNode) -> Vec<&Value> {
        p.post_order_iter::<NoSharing>().into_witnesses().collect()
    }

    fn pre(v: &Value) -> Preimage32 {
        v.iter_padded()
            .try_collect_bytes()
            .unwrap()
            .try_into()
            .unwrap()
    }

    #[test]
    fn malformed_sort_and_hidden_cmr() {
        let orig = Arc::new(or(P::After(1), P::After(2)));
        let sorted = P::And {
            left: orig.clone(),
            right: Arc::new(or(P::After(3), P::After(4))),
        }
        .sorted();

        assert_eq!(
            sorted,
            and(or(P::After(4), P::After(3)), or(P::After(2), P::After(1)))
        );
        assert_eq!(*orig, or(P::After(1), P::After(2)));

        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let sat = mk_sat(ctx, &env);

            for pol in [
                P::After(500_000_000),
                P::After(u32::MAX),
                P::Threshold(0, vec![]),
                P::Threshold(2, vec![P::Trivial]),
                P::Threshold(usize::MAX, vec![P::Trivial]),
            ] {
                assert!(matches!(
                    pol.satisfy(&sat, &env),
                    Err(SatisfierError::Unsatisfiable)
                ));
                assert_eq!(
                    (pol.commit().cmr(), pol.cmr()),
                    (pol.cmr(), Cmr::fail(FailEntropy::ZERO))
                );
            }

            let img = *sat.preimages.keys().next().unwrap();
            let disjunction = or(
                P::Sha256(sha256::Hash::from_byte_array([9; 32])),
                P::Sha256(img),
            );
            assert_eq!(
                disjunction.commit().cmr(),
                disjunction.satisfy(&sat, &env).unwrap().cmr()
            );
        });
    }

    #[test]
    fn satisfy_leaves_and_timelocks() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let sat = mk_sat(ctx, &env);

            let unsat = P::Unsatisfiable(FailEntropy::ZERO);
            assert!(unsat.satisfy(&sat, &env).is_err());
            let fin = unsat
                .commit()
                .finalize(&mut SimpleFinalizer::new(std::iter::empty()))
                .unwrap();
            assert!(!exec(&fin, &env));

            let triv = P::Trivial.satisfy(&sat, &env).unwrap();
            assert!(wits(&triv).is_empty() && exec(&triv, &env));

            let xonly = *sat.signatures.keys().next().unwrap();
            let pk_p = P::Key(xonly).satisfy(&sat, &env).unwrap();
            let w = wits(&pk_p);
            assert_eq!(w.len(), 1);
            let msg =
                secp256k1_zkp::Message::from_digest(env.c_tx_env().sighash_all().to_byte_array());
            let sig = secp256k1_zkp::schnorr::Signature::from_slice(
                &w[0].iter_padded().try_collect_bytes().unwrap(),
            )
            .unwrap();
            sig.verify(&msg, &xonly).unwrap();
            assert!(exec(&pk_p, &env));

            let img = *sat.preimages.keys().next().unwrap();
            let sha_p = P::Sha256(img).satisfy(&sat, &env).unwrap();
            let w = wits(&sha_p);
            assert_eq!(w.len(), 1);
            assert_eq!(pre(w[0]), sat.preimages[&img]);
            assert!(exec(&sha_p, &env));
        });

        let lt_env = ElementsEnv::dummy_with(
            elements::LockTime::Blocks(Height::from_consensus(42).unwrap()),
            elements::Sequence::ZERO,
        );
        let seq_env = ElementsEnv::dummy_with(
            elements::LockTime::ZERO,
            elements::Sequence::from_consensus(42),
        );

        for (env, mk) in [
            (lt_env, P::After as fn(u32) -> P),
            (seq_env, |n| P::Older(n as u16)),
        ] {
            types::Context::with_context(|ctx| {
                let sat = mk_sat(ctx, &env);

                for n in [41, 42] {
                    let p = mk(n).satisfy(&sat, &env).unwrap();
                    assert!(wits(&p).is_empty() && exec(&p, &env));
                }
                assert!(mk(43).satisfy(&sat, &env).is_err());
            });
        }
    }

    #[test]
    fn cheapest_visible_branches_win_in_policy_order() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let sat = mk_sat(ctx, &env);
            let expensive = P::Sha256(*sat.preimages.keys().next().unwrap());

            for (left, right, selector) in [
                (expensive.clone(), P::Trivial, 1),
                (P::Trivial, expensive.clone(), 0),
                (P::Trivial, P::Trivial, 0),
            ] {
                let program = or(left, right).satisfy(&sat, &env).unwrap();
                assert_eq!(wits(&program), [&Value::u1(selector)]);
            }

            let branches = vec![
                expensive,
                P::Trivial,
                P::Trivial,
                P::Unsatisfiable(FailEntropy::ZERO),
            ];

            for (k, expected) in [(0, [0, 0, 0, 0]), (1, [0, 1, 0, 0]), (2, [0, 1, 1, 0])] {
                let policy = P::Threshold(k, branches.clone());
                let program = policy.satisfy(&sat, &env).unwrap();

                assert_eq!(program.cmr(), policy.cmr());
                assert_eq!(wits(&program), expected.map(Value::u1).each_ref());
            }
        });
    }

    #[test]
    fn satisfy_and_or_thresh() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let sat = mk_sat(ctx, &env);
            let imgs: Vec<_> = sat.preimages.keys().copied().collect();
            let pres: Vec<_> = imgs.iter().map(|x| sat.preimages[x]).collect();
            let miss = |j| sha256::Hash::from_byte_array([j; 32]);

            let p_and_ok = and(P::Sha256(imgs[0]), P::Sha256(imgs[1]))
                .satisfy(&sat, &env)
                .unwrap();
            let witnesses = wits(&p_and_ok);

            assert_eq!(witnesses.len(), 2);
            assert_eq!(pre(witnesses[0]), pres[0]);
            assert_eq!(pre(witnesses[1]), pres[1]);
            assert!(exec(&p_and_ok, &env));

            for (l, r) in [(miss(0), imgs[1]), (imgs[0], miss(0))] {
                assert!(and(P::Sha256(l), P::Sha256(r)).satisfy(&sat, &env).is_err());
            }

            for (l, r, exp) in [
                (imgs[0], imgs[1], Some(false)),
                (imgs[0], miss(1), Some(false)),
                (miss(0), imgs[1], Some(true)),
                (miss(0), miss(1), None),
            ] {
                let pol = or(P::Sha256(l), P::Sha256(r));
                let Some(bit) = exp else {
                    assert!(pol.satisfy(&sat, &env).is_err());
                    continue;
                };

                let p = pol.satisfy(&sat, &env).unwrap();
                let witnesses = wits(&p);

                assert_eq!(witnesses.len(), 2);
                assert_eq!(*witnesses[0], Value::u1(bit.into()));
                assert_eq!(pre(witnesses[1]), pres[usize::from(bit)]);
                assert!(exec(&p, &env));
            }

            for mask in 0u8..8 {
                let bits = [(mask & 1) != 0, (mask & 2) != 0, (mask & 4) != 0];
                let subs = (0..3)
                    .map(|j| P::Sha256(if bits[j] { imgs[j] } else { miss(j as u8) }))
                    .collect();
                let pol = P::Threshold(2, subs);
                let exp = match mask.count_ones() {
                    3 => Some([bits[0], bits[1], false]),
                    2 => Some(bits),
                    _ => None,
                };
                let Some(exp) = exp else {
                    assert!(pol.satisfy(&sat, &env).is_err());
                    continue;
                };

                let p = pol.satisfy(&sat, &env).unwrap();
                let mut witnesses = wits(&p).into_iter();

                for (bit, preimage) in exp.into_iter().zip(&pres) {
                    assert_eq!(witnesses.next(), Some(&Value::u1(bit.into())));
                    if bit {
                        assert_eq!(witnesses.next().map(pre).as_ref(), Some(preimage));
                    }
                }
                assert_eq!(witnesses.next(), None);
                assert!(exec(&p, &env));
            }
        });
    }
}
