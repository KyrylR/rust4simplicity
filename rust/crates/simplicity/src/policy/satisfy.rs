// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::analysis::Cost;
use crate::jet::elements::ElementsEnv;
use crate::node::{ConstructNode, Hiding, RedeemNode};
use crate::policy::{ToXOnlyPubkey, serialize};
use crate::{Cmr, Policy, Value, types};

use elements::bitcoin;
use elements::locktime::Height;
use std::sync::Arc;

/// Type alias for 32-byte preimage.
pub type Preimage32 = [u8; 32];

/// Lookup table for signatures, hash preimages, etc.
///
/// Every method has a default implementation that simply returns `None`
/// on every query. Users are expected to override the methods that they
/// have data for.
pub trait Satisfier<'brand, Pk: ToXOnlyPubkey> {
    /// Given the external Taproot public key, look up a Schnorr signature (for the sighash_all
    /// sighash mode for the program's Tapbranch) with that key.
    fn lookup_signature(&self, _: &Pk) -> Option<elements::SchnorrSig> {
        None
    }

    /// Given a SHA256 hash, look up its preimage.
    fn lookup_sha256(&self, _: &Pk::Sha256) -> Option<Preimage32> {
        None
    }

    /// Assert that a relative lock time is satisfied.
    fn check_older(&self, _: elements::Sequence) -> bool {
        false
    }

    /// Assert that an absolute lock time is satisfied.
    fn check_after(&self, _: elements::LockTime) -> bool {
        false
    }

    /// Returns a type inference context to be used when constructing programs.
    ///
    /// Required so [`Self::lookup_asm_program`] can return a [`ConstructNode`]
    /// sharing the same type inference context.
    fn inference_context(&self) -> &types::Context<'brand>;

    /// Given a CMR, look up a matching assembly program.
    ///
    /// It is the **responsibility of the implementor** to ensure that the returned assembly
    /// program has sufficient witness data to successfully run on the Bit Machine, or return `None`.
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

type SatResult<'brand> = Hiding<'brand, Arc<ConstructNode<'brand>>>;

fn ok_if(condition: bool, expr: SatResult) -> SatResult {
    if condition { expr } else { expr.hide() }
}

impl<Pk: ToXOnlyPubkey> Policy<Pk> {
    fn satisfy_internal<'brand, S: Satisfier<'brand, Pk>>(
        &self,
        satisfier: &S,
    ) -> SatResult<'brand> {
        let ctx = satisfier.inference_context();
        match self {
            Policy::Unsatisfiable(entropy) => {
                serialize::unsatisfiable::<SatResult>(ctx, *entropy).hide()
            }
            Policy::Trivial => serialize::trivial(ctx),
            Policy::Key(key) => {
                let sig = satisfier
                    .lookup_signature(key)
                    .map(|s| Value::u512(s.sig.serialize()));
                ok_if(sig.is_some(), serialize::key(ctx, key, sig))
            }
            Policy::After(n) => {
                let Ok(h) = Height::from_consensus(*n) else {
                    return serialize::after::<SatResult>(ctx, *n).hide();
                };
                ok_if(
                    satisfier.check_after(elements::LockTime::Blocks(h)),
                    serialize::after(ctx, *n),
                )
            }
            Policy::Older(n) => ok_if(
                satisfier.check_older(elements::Sequence((*n).into())),
                serialize::older(ctx, *n),
            ),
            Policy::Sha256(hash) => {
                let pre = satisfier.lookup_sha256(hash).map(Value::u256);
                ok_if(pre.is_some(), serialize::sha256::<Pk, _, _>(ctx, hash, pre))
            }
            Policy::And { left, right } => serialize::and(
                &left.satisfy_internal(satisfier),
                &right.satisfy_internal(satisfier),
            ),
            Policy::Or { left, right } => {
                let (l, r) = (
                    left.satisfy_internal(satisfier),
                    right.satisfy_internal(satisfier),
                );
                let cost = |n: &Arc<ConstructNode>| {
                    n.finalize_unpruned()
                        .expect("serialization should be sound")
                        .bounds()
                        .cost
                };
                let take_right = match (l.as_node(), r.as_node()) {
                    (Some(l), Some(r)) => cost(r) < cost(l),
                    (None, Some(..)) => true,
                    _ => false,
                };
                ok_if(
                    l.as_node().is_some() || r.as_node().is_some(),
                    serialize::or(&l, &r, Some(Value::u1(u8::from(take_right)))),
                )
            }
            Policy::Threshold(k, subs) => {
                let Some(k) = serialize::threshold_k(*k, subs.len()) else {
                    return serialize::unsatisfiable::<SatResult>(ctx, crate::FailEntropy::ZERO)
                        .hide();
                };
                let subs_res: Vec<_> = subs.iter().map(|s| s.satisfy_internal(satisfier)).collect();
                let costs: Vec<_> = subs_res
                    .iter()
                    .map(|r| {
                        r.as_node()
                            .and_then(|n| n.finalize_unpruned().ok())
                            .map_or(Cost::CONSENSUS_MAX, |r| r.bounds().cost)
                    })
                    .collect();
                let mut selected: Vec<_> = (0..costs.len()).collect();
                selected.sort_by_key(|&i| costs[i]);
                selected.truncate(k as usize);
                let ok = selected.iter().all(|&i| subs_res[i].as_node().is_some());
                let wits: Vec<_> = (0..subs_res.len())
                    .map(|i| Some(Value::u1(u8::from(selected.contains(&i)))))
                    .collect();
                ok_if(ok, serialize::threshold(k, &subs_res, &wits))
            }
        }
    }

    /// Return the policy program with satisfying witness data.
    ///
    /// The program is run on the Bit Machine for pruning,
    /// so the transaction environment needs to be provided.
    pub fn satisfy<'brand, S: Satisfier<'brand, Pk>>(
        &self,
        satisfier: &S,
        env: &ElementsEnv<impl core::borrow::Borrow<elements::Transaction>>,
    ) -> Result<Arc<RedeemNode>, SatisfierError> {
        self.satisfy_internal(satisfier)
            .into_node()
            .ok_or(SatisfierError::Unsatisfiable)?
            .finalize_unpruned()
            .expect("serialization should be sound")
            .prune(env)
            .map_err(SatisfierError::AssemblyFailed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bit_encoding::BitCollector;
    use crate::dag::{DagLike, NoSharing};
    use crate::jet::elements::ElementsEnv;
    use crate::node::SimpleFinalizer;
    use crate::{BitMachine, FailEntropy, SimplicityKey};
    use elements::bitcoin::hashes::{Hash, sha256};
    use elements::bitcoin::key::{Keypair, XOnlyPublicKey};
    use elements::secp256k1_zkp;
    use std::collections::HashMap;
    use std::sync::Arc;

    pub struct PolicySatisfier<'a, 'brand, Pk: SimplicityKey> {
        pub context: types::Context<'brand>,
        pub preimages: HashMap<Pk::Sha256, Preimage32>,
        pub signatures: HashMap<Pk, elements::SchnorrSig>,
        pub assembly: HashMap<Cmr, Arc<ConstructNode<'brand>>>,
        pub tx: &'a elements::Transaction,
        pub index: usize,
    }

    impl<'brand, Pk: ToXOnlyPubkey> Satisfier<'brand, Pk> for PolicySatisfier<'_, 'brand, Pk> {
        fn inference_context(&self) -> &types::Context<'brand> {
            &self.context
        }

        fn lookup_signature(&self, pk: &Pk) -> Option<elements::SchnorrSig> {
            self.signatures.get(pk).copied()
        }

        fn lookup_sha256(&self, hash: &Pk::Sha256) -> Option<Preimage32> {
            self.preimages.get(hash).copied()
        }

        fn check_older(&self, sequence: elements::Sequence) -> bool {
            let self_sequence = self.tx.input[self.index].sequence;
            Satisfier::<Pk>::check_older(&(&self.context, self_sequence), sequence)
        }

        fn check_after(&self, locktime: elements::LockTime) -> bool {
            Satisfier::<Pk>::check_after(&(&self.context, self.tx.lock_time), locktime)
        }

        fn lookup_asm_program(&self, cmr: Cmr) -> Option<Arc<ConstructNode<'brand>>> {
            self.assembly.get(&cmr).cloned()
        }
    }

    fn get_satisfier<'tx, 'brand, T: core::borrow::Borrow<elements::Transaction>>(
        context: types::Context<'brand>,
        env: &'tx ElementsEnv<T>,
    ) -> PolicySatisfier<'tx, 'brand, XOnlyPublicKey> {
        let mut preimages = HashMap::new();

        for i in 0..3 {
            let preimage = [i; 32];
            preimages.insert(sha256::Hash::hash(&preimage), preimage);
        }

        let secp = secp256k1_zkp::Secp256k1::new();
        let mut rng = secp256k1_zkp::rand::rngs::ThreadRng::default();
        let mut signatures = HashMap::new();

        for _ in 0..3 {
            let keypair = Keypair::new(&secp, &mut rng);
            let xonly = keypair.x_only_public_key().0;

            let sighash = env.c_tx_env().sighash_all();
            let msg = secp256k1_zkp::Message::from_digest(sighash.to_byte_array());
            let sig = elements::SchnorrSig {
                sig: keypair.sign_schnorr(msg),
                hash_ty: elements::SchnorrSighashType::All,
            };

            signatures.insert(xonly, sig);
        }

        PolicySatisfier {
            context,
            preimages,
            signatures,
            assembly: HashMap::new(),
            tx: env.tx(),
            index: env.ix() as usize,
        }
    }

    fn execute_successful<T: core::borrow::Borrow<elements::Transaction>>(
        program: Arc<RedeemNode>,
        env: &ElementsEnv<T>,
    ) {
        let mut mac = BitMachine::for_program(&program).unwrap();
        assert!(mac.exec(&program, env).is_ok());
    }

    fn execute_unsuccessful<T: core::borrow::Borrow<elements::Transaction>>(
        program: Arc<RedeemNode>,
        env: &ElementsEnv<T>,
    ) {
        let mut mac = BitMachine::for_program(&program).unwrap();
        assert!(mac.exec(&program, env).is_err());
    }

    fn to_witness(program: &RedeemNode) -> Vec<&Value> {
        program
            .post_order_iter::<NoSharing>()
            .into_witnesses()
            .collect()
    }

    #[test]
    fn malformed_fragments_are_unsatisfiable() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let satisfier = get_satisfier(ctx, &env);
            for policy in [
                Policy::After(500_000_000),
                Policy::After(u32::MAX),
                Policy::Threshold(0, vec![]),
                Policy::Threshold(2, vec![Policy::Trivial]),
                Policy::Threshold(usize::MAX, vec![Policy::Trivial]),
            ] {
                assert!(matches!(
                    policy.satisfy(&satisfier, &env),
                    Err(SatisfierError::Unsatisfiable)
                ));
                assert_eq!(policy.commit().cmr(), policy.cmr());
                assert_eq!(policy.cmr(), Cmr::fail(FailEntropy::ZERO));
            }
        });
    }

    #[test]
    fn sorting_descends_into_shared_children() {
        type P = Policy<XOnlyPublicKey>;
        let child = |l, r| P::Or {
            left: Arc::new(P::After(l)),
            right: Arc::new(P::After(r)),
        };
        let original = Arc::new(child(1, 2));
        let sorted = P::And {
            left: original.clone(),
            right: Arc::new(child(3, 4)),
        }
        .sorted();
        assert_eq!(
            sorted,
            P::And {
                left: Arc::new(child(4, 3)),
                right: Arc::new(child(2, 1))
            }
        );
        assert_eq!(*original, child(1, 2));
    }

    #[test]
    fn satisfy_unsatisfiable() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let satisfier = get_satisfier(ctx, &env);
            let policy = Policy::Unsatisfiable(FailEntropy::ZERO);

            assert!(policy.satisfy(&satisfier, &env).is_err());

            let commit = policy.commit();
            let program = commit
                .finalize(&mut SimpleFinalizer::new(std::iter::empty()))
                .expect("finalize");

            execute_unsuccessful(program, &env);
        });
    }

    #[test]
    fn satisfy_trivial() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let satisfier = get_satisfier(ctx, &env);
            let policy = Policy::Trivial;

            let program = policy.satisfy(&satisfier, &env).expect("satisfiable");
            let witness = to_witness(&program);
            assert!(witness.is_empty());

            execute_successful(program, &env);
        });
    }

    #[test]
    fn satisfy_pk() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let satisfier = get_satisfier(ctx, &env);
            let mut it = satisfier.signatures.keys();
            let xonly = it.next().unwrap();
            let policy = Policy::Key(*xonly);

            let program = policy.satisfy(&satisfier, &env).expect("satisfiable");
            let witness = to_witness(&program);
            assert_eq!(1, witness.len());

            let sighash = env.c_tx_env().sighash_all();
            let message = secp256k1_zkp::Message::from_digest(sighash.to_byte_array());
            let signature_bytes = witness[0]
                .iter_padded()
                .try_collect_bytes()
                .expect("to bytes");
            let signature = secp256k1_zkp::schnorr::Signature::from_slice(&signature_bytes)
                .expect("to signature");
            assert!(signature.verify(&message, xonly).is_ok());

            execute_successful(program, &env);
        });
    }

    #[test]
    fn satisfy_sha256() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let satisfier = get_satisfier(ctx, &env);
            let mut it = satisfier.preimages.keys();
            let image = *it.next().unwrap();
            let policy = Policy::Sha256(image);

            let program = policy.satisfy(&satisfier, &env).expect("satisfiable");
            let witness = to_witness(&program);
            assert_eq!(1, witness.len());

            let witness_bytes = witness[0]
                .iter_padded()
                .try_collect_bytes()
                .expect("to bytes");
            let witness_preimage =
                Preimage32::try_from(witness_bytes.as_slice()).expect("to array");
            let preimage = *satisfier.preimages.get(&image).unwrap();
            assert_eq!(preimage, witness_preimage);

            execute_successful(program, &env);
        });
    }

    #[test]
    fn satisfy_after() {
        types::Context::with_context(|ctx| {
            let height = Height::from_consensus(42).unwrap();
            let env = ElementsEnv::dummy_with(
                elements::LockTime::Blocks(height),
                elements::Sequence::ZERO,
            );
            let satisfier = get_satisfier(ctx, &env);

            let policy0 = Policy::After(41);
            let program = policy0.satisfy(&satisfier, &env).expect("satisfiable");
            let witness = to_witness(&program);
            assert!(witness.is_empty());
            execute_successful(program, &env);

            let policy1 = Policy::After(42);
            let program = policy1.satisfy(&satisfier, &env).expect("satisfiable");
            let witness = to_witness(&program);
            assert!(witness.is_empty());
            execute_successful(program, &env);

            let policy2 = Policy::After(43);
            assert!(policy2.satisfy(&satisfier, &env).is_err(), "unsatisfiable");
        });
    }

    #[test]
    fn satisfy_older() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy_with(
                elements::LockTime::ZERO,
                elements::Sequence::from_consensus(42),
            );
            let satisfier = get_satisfier(ctx, &env);

            let policy0 = Policy::Older(41);
            let program = policy0.satisfy(&satisfier, &env).expect("satisfiable");
            let witness = to_witness(&program);
            assert!(witness.is_empty());
            execute_successful(program, &env);

            let policy1 = Policy::Older(42);
            let program = policy1.satisfy(&satisfier, &env).expect("satisfiable");
            let witness = to_witness(&program);
            assert!(witness.is_empty());
            execute_successful(program, &env);

            let policy2 = Policy::Older(43);
            assert!(policy2.satisfy(&satisfier, &env).is_err(), "unsatisfiable");
        });
    }

    #[test]
    fn satisfy_and() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let satisfier = get_satisfier(ctx, &env);
            let images: Vec<_> = satisfier.preimages.keys().copied().collect();
            let preimages: Vec<_> = images
                .iter()
                .map(|x| satisfier.preimages.get(x).unwrap())
                .collect();

            // Policy 0

            let policy0 = Policy::And {
                left: Arc::new(Policy::Sha256(images[0])),
                right: Arc::new(Policy::Sha256(images[1])),
            };
            let program = policy0.satisfy(&satisfier, &env).expect("satisfiable");
            let witness = to_witness(&program);
            assert_eq!(2, witness.len());

            for i in 0..2 {
                let preimage_bytes = witness[i]
                    .iter_padded()
                    .try_collect_bytes()
                    .expect("to bytes");
                let witness_preimage =
                    Preimage32::try_from(preimage_bytes.as_slice()).expect("to array");
                assert_eq!(preimages[i], &witness_preimage);
            }

            execute_successful(program, &env);

            // Policy 1

            let policy1 = Policy::And {
                left: Arc::new(Policy::Sha256(sha256::Hash::from_byte_array([0; 32]))),
                right: Arc::new(Policy::Sha256(images[1])),
            };
            assert!(policy1.satisfy(&satisfier, &env).is_err());

            // Policy 2

            let policy2 = Policy::And {
                left: Arc::new(Policy::Sha256(images[0])),
                right: Arc::new(Policy::Sha256(sha256::Hash::from_byte_array([0; 32]))),
            };
            assert!(policy2.satisfy(&satisfier, &env).is_err());
        });
    }

    #[test]
    fn satisfy_or() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let satisfier = get_satisfier(ctx, &env);
            let images: Vec<_> = satisfier.preimages.keys().copied().collect();
            let preimages: Vec<_> = images.iter().map(|x| satisfier.preimages[x]).collect();

            let assert_branch = |policy: &Policy<XOnlyPublicKey>, bit: bool| {
                let program = policy.satisfy(&satisfier, &env).expect("satisfiable");
                let witness = to_witness(&program);
                assert_eq!(2, witness.len());

                assert_eq!(Value::u1(u8::from(bit)), *witness[0]);
                let preimage_bytes = witness[1]
                    .iter_padded()
                    .try_collect_bytes()
                    .expect("to bytes");
                let witness_preimage =
                    Preimage32::try_from(preimage_bytes.as_slice()).expect("to array");
                assert_eq!(preimages[usize::from(bit)], witness_preimage);

                execute_successful(program, &env);
            };

            // Policy 0

            let policy0 = Policy::Or {
                left: Arc::new(Policy::Sha256(images[0])),
                right: Arc::new(Policy::Sha256(images[1])),
            };
            assert_branch(&policy0, false);

            // Policy 1

            let policy1 = Policy::Or {
                left: Arc::new(Policy::Sha256(images[0])),
                right: Arc::new(Policy::Sha256(sha256::Hash::from_byte_array([1; 32]))),
            };
            assert_branch(&policy1, false);

            // Policy 2

            let policy2 = Policy::Or {
                left: Arc::new(Policy::Sha256(sha256::Hash::from_byte_array([0; 32]))),
                right: Arc::new(Policy::Sha256(images[1])),
            };
            assert_branch(&policy2, true);

            // Policy 3

            let policy3 = Policy::Or {
                left: Arc::new(Policy::Sha256(sha256::Hash::from_byte_array([0; 32]))),
                right: Arc::new(Policy::Sha256(sha256::Hash::from_byte_array([1; 32]))),
            };
            assert!(policy3.satisfy(&satisfier, &env).is_err());
        });
    }

    #[test]
    fn satisfy_thresh() {
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let satisfier = get_satisfier(ctx, &env);
            let images: Vec<_> = satisfier.preimages.keys().copied().collect();
            let preimages: Vec<_> = images
                .iter()
                .map(|x| satisfier.preimages.get(x).unwrap())
                .collect();

            let assert_branches = |policy: &Policy<XOnlyPublicKey>, bits: &[bool]| {
                let program = policy.satisfy(&satisfier, &env).expect("satisfiable");
                let witness = to_witness(&program);
                assert_eq!(
                    witness.len(),
                    bits.len() + bits.iter().filter(|b| **b).count(),
                );

                let mut witidx = 0;
                for (bit_n, bit) in bits.iter().copied().enumerate() {
                    assert_eq!(*witness[witidx], Value::u1(bit.into()));
                    witidx += 1;
                    if bit {
                        let preimage_bytes = witness[witidx]
                            .iter_padded()
                            .try_collect_bytes()
                            .expect("to bytes");
                        let witness_preimage =
                            Preimage32::try_from(preimage_bytes.as_slice()).expect("to array");
                        assert_eq!(preimages[bit_n], &witness_preimage);
                        witidx += 1;
                    }
                }

                execute_successful(program, &env);
            };

            let image_from_bit = |bit: bool, j: u8| {
                if bit {
                    images[j as usize]
                } else {
                    sha256::Hash::from_byte_array([j; 32])
                }
            };

            for &bit0 in &[true, false] {
                let image0 = image_from_bit(bit0, 0);

                for &bit1 in &[true, false] {
                    let image1 = image_from_bit(bit1, 1);

                    for &bit2 in &[true, false] {
                        let image2 = image_from_bit(bit2, 2);

                        let policy = Policy::Threshold(
                            2,
                            vec![
                                Policy::Sha256(image0),
                                Policy::Sha256(image1),
                                Policy::Sha256(image2),
                            ],
                        );

                        match u8::from(bit0) + u8::from(bit1) + u8::from(bit2) {
                            3 => assert_branches(&policy, &[bit0, bit1, false]),
                            2 => assert_branches(&policy, &[bit0, bit1, bit2]),
                            _ => assert!(policy.satisfy(&satisfier, &env).is_err()),
                        }
                    }
                }
            }
        });
    }

    #[test]
    fn satisfy_hidden_branch_cmr_matches_commit() {
        // Regression test: when a policy branch is unsatisfiable it becomes a
        // "hidden" node during satisfaction. That hidden node flows through
        // `drop_` (in `policy::serialize::or`) and then a `case` that becomes an
        // assertion. The hidden node's CMR must be wrapped as it passes through
        // the `drop_` combinator, otherwise the satisfied program's Merkle root
        // no longer matches the committed policy's Merkle root.
        types::Context::with_context(|ctx| {
            let env = ElementsEnv::dummy();
            let satisfier = get_satisfier(ctx, &env);
            let images: Vec<_> = satisfier.preimages.keys().copied().collect();

            // Left branch is unsatisfiable (unknown preimage) => hidden.
            let policy = Policy::Or {
                left: Arc::new(Policy::Sha256(sha256::Hash::from_byte_array([9; 32]))),
                right: Arc::new(Policy::Sha256(images[0])),
            };

            let committed_cmr = policy.commit().cmr();
            let program = policy.satisfy(&satisfier, &env).expect("satisfiable");
            let satisfied_cmr = program.cmr();

            assert_eq!(
                committed_cmr, satisfied_cmr,
                "satisfied program CMR ({satisfied_cmr}) must equal committed policy CMR ({committed_cmr})",
            );
        });
    }
}
