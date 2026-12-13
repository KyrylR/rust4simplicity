// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::analysis::Cost;
use crate::jet::elements::ElementsEnv;
use crate::node::{ConstructNode, CoreConstructible, Hiding, RedeemNode};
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

fn branch_cost(node: &ConstructNode) -> Result<Cost, crate::FinalizeError> {
    Ok(node.finalize_unpruned()?.bounds().cost)
}

impl<Pk: ToXOnlyPubkey> Policy<Pk> {
    fn satisfy_internal<'brand, S: Satisfier<'brand, Pk>>(
        &self,
        satisfier: &S,
    ) -> SatResult<'brand> {
        let ctx = satisfier.inference_context();
        match self {
            Policy::Unsatisfiable(entropy) => SatResult::fail(ctx, *entropy).hide(),
            Policy::Trivial => SatResult::unit(ctx),
            Policy::Key(key) => {
                let sig = satisfier
                    .lookup_signature(key)
                    .map(|s| Value::u512(s.sig.serialize()));
                ok_if(sig.is_some(), serialize::key(ctx, key, sig))
            }
            Policy::After(n) => {
                let satisfied = Height::from_consensus(*n)
                    .is_ok_and(|h| satisfier.check_after(elements::LockTime::Blocks(h)));
                ok_if(satisfied, serialize::after(ctx, *n))
            }
            Policy::Older(n) => ok_if(
                satisfier.check_older(elements::Sequence((*n).into())),
                serialize::older(ctx, *n),
            ),
            Policy::Sha256(hash) => {
                let pre = satisfier.lookup_sha256(hash).map(Value::u256);
                ok_if(pre.is_some(), serialize::sha256::<Pk, _, _>(ctx, hash, pre))
            }
            Policy::And { left, right } => SatResult::comp(
                &left.satisfy_internal(satisfier),
                &right.satisfy_internal(satisfier),
            )
            .expect("consistent types"),
            Policy::Or { left, right } => {
                let l = left.satisfy_internal(satisfier);
                let r = right.satisfy_internal(satisfier);
                let take_right = match (l.as_node(), r.as_node()) {
                    (Some(l), Some(r)) => {
                        let [left, right] =
                            [l, r].map(|n| branch_cost(n).expect("serialization should be sound"));
                        right < left
                    }
                    (None, Some(_)) => true,
                    _ => false,
                };
                serialize::or(&l, &r, Some(Value::u1(take_right.into())))
            }
            Policy::Threshold(k, subs) => {
                let Some(k) = serialize::threshold_k(*k, subs.len()) else {
                    return SatResult::fail(ctx, crate::FailEntropy::ZERO).hide();
                };
                let branches: Vec<_> = subs.iter().map(|s| s.satisfy_internal(satisfier)).collect();
                let mut ranked = Vec::with_capacity(branches.len());
                for (i, branch) in branches.iter().enumerate() {
                    let cost = branch
                        .as_node()
                        .and_then(|n| branch_cost(n).ok())
                        .unwrap_or(Cost::CONSENSUS_MAX);
                    ranked.push((cost, i));
                }
                ranked.sort_unstable(); // Original index breaks equal-cost ties.
                let mut bits = vec![Some(Value::u1(0)); branches.len()];
                let mut ok = true;
                for (_, i) in ranked.into_iter().take(k as usize) {
                    bits[i] = Some(Value::u1(1));
                    ok &= branches[i].as_node().is_some();
                }
                ok_if(ok, serialize::threshold(k, &branches, &bits))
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

    type P = Policy<XOnlyPublicKey>;
    fn p_and(l: P, r: P) -> P {
        P::And {
            left: Arc::new(l),
            right: Arc::new(r),
        }
    }
    fn p_or(l: P, r: P) -> P {
        P::Or {
            left: Arc::new(l),
            right: Arc::new(r),
        }
    }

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

    fn mk_sat<'tx, 'b, T: core::borrow::Borrow<elements::Transaction>>(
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

    fn exec<T: core::borrow::Borrow<elements::Transaction>>(
        p: &RedeemNode,
        e: &ElementsEnv<T>,
    ) -> bool {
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
        let orig = Arc::new(p_or(P::After(1), P::After(2)));
        let sorted = P::And {
            left: orig.clone(),
            right: Arc::new(p_or(P::After(3), P::After(4))),
        }
        .sorted();
        assert_eq!(
            sorted,
            p_and(
                p_or(P::After(4), P::After(3)),
                p_or(P::After(2), P::After(1))
            )
        );
        assert_eq!(*orig, p_or(P::After(1), P::After(2)));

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
            let or = p_or(
                P::Sha256(sha256::Hash::from_byte_array([9; 32])),
                P::Sha256(img),
            );
            assert_eq!(or.commit().cmr(), or.satisfy(&sat, &env).unwrap().cmr());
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
            assert!(sig.verify(&msg, &xonly).is_ok() && exec(&pk_p, &env));

            let img = *sat.preimages.keys().next().unwrap();
            let sha_p = P::Sha256(img).satisfy(&sat, &env).unwrap();
            let w = wits(&sha_p);
            assert!(w.len() == 1 && pre(w[0]) == sat.preimages[&img] && exec(&sha_p, &env));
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
            let or = p_or(expensive.clone(), P::Trivial)
                .satisfy(&sat, &env)
                .unwrap();
            assert_eq!(wits(&or), [&Value::u1(1)]);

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

            let p_and_ok = p_and(P::Sha256(imgs[0]), P::Sha256(imgs[1]))
                .satisfy(&sat, &env)
                .unwrap();
            let w = wits(&p_and_ok);
            assert!(
                w.len() == 2
                    && pre(w[0]) == pres[0]
                    && pre(w[1]) == pres[1]
                    && exec(&p_and_ok, &env)
            );
            for (l, r) in [(miss(0), imgs[1]), (imgs[0], miss(0))] {
                assert!(
                    p_and(P::Sha256(l), P::Sha256(r))
                        .satisfy(&sat, &env)
                        .is_err()
                );
            }

            for (l, r, exp) in [
                (imgs[0], imgs[1], Some(false)),
                (imgs[0], miss(1), Some(false)),
                (miss(0), imgs[1], Some(true)),
                (miss(0), miss(1), None),
            ] {
                let pol = p_or(P::Sha256(l), P::Sha256(r));
                let Some(bit) = exp else {
                    assert!(pol.satisfy(&sat, &env).is_err());
                    continue;
                };
                let p = pol.satisfy(&sat, &env).unwrap();
                let w = wits(&p);
                assert!(
                    w.len() == 2
                        && *w[0] == Value::u1(bit.into())
                        && pre(w[1]) == pres[usize::from(bit)]
                        && exec(&p, &env)
                );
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
                let w = wits(&p);
                let mut k = 0;
                for (j, bit) in exp.into_iter().enumerate() {
                    assert_eq!(*w[k], Value::u1(bit.into()));
                    k += 1;
                    if bit {
                        assert_eq!(pre(w[k]), pres[j]);
                        k += 1;
                    }
                }
                assert!(k == w.len() && exec(&p, &env));
            }
        });
    }
}
