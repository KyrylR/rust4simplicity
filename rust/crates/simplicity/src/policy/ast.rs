// SPDX-License-Identifier: MIT OR Apache-2.0

//! # Abstract Policies
//!
//! These policies represent spending conditions in the most simplest form
//! Policies are combination of `and`, `or` and `thresh` fragments. For example,
//! or(pk(A),pk(B)) represents a policy that can be spend with either pk(A) or pk(B).
//! These policies can be compiled to Simplicity and also be lifted back up from
//! Simplicity expressions to policy.

use std::sync::Arc;
use std::{fmt, mem};

use crate::node::{ConstructNode, CoreConstructible, WitnessConstructible};
use crate::policy::serialize;
use crate::{Cmr, CommitNode, FailEntropy, SimplicityKey, ToXOnlyPubkey, Translator, Value, types};

/// Policy that expresses spending conditions for Simplicity.
///
/// The policy can be compiled into a Simplicity program and executed on the Bit Machine,
/// given a witness.
///
/// Furthermore, the policy can be normalized and is amenable to semantic analysis.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Policy<Pk: SimplicityKey> {
    /// Unsatisfiable
    Unsatisfiable(FailEntropy),
    /// Trivially satisfiable
    Trivial,
    /// Provide a signature that matches the given public key and some given message hash
    Key(Pk),
    /// Absolute timelock
    After(u32),
    /// Relative timelock
    Older(u16),
    /// Provide the preimage of the given SHA256 hash image
    Sha256(Pk::Sha256),
    /// Satisfy both of the given sub-policies
    And {
        left: Arc<Policy<Pk>>,
        right: Arc<Policy<Pk>>,
    },
    /// Satisfy exactly one of the given sub-policies
    Or {
        left: Arc<Policy<Pk>>,
        right: Arc<Policy<Pk>>,
    },
    /// Satisfy exactly `k` of the given sub-policies
    Threshold(usize, Vec<Policy<Pk>>),
}

impl<Pk: ToXOnlyPubkey> Policy<Pk> {
    fn serialize_no_witness<'brand, N>(&self, ctx: &types::Context<'brand>) -> N
    where
        N: CoreConstructible<'brand> + WitnessConstructible<'brand, Option<Value>>,
    {
        match self {
            Policy::Unsatisfiable(e) => serialize::unsatisfiable(ctx, *e),
            Policy::Trivial => serialize::trivial(ctx),
            Policy::After(n) => serialize::after(ctx, *n),
            Policy::Older(n) => serialize::older(ctx, *n),
            Policy::Key(k) => serialize::key(ctx, k, None),
            Policy::Sha256(h) => serialize::sha256::<Pk, _, _>(ctx, h, None),
            Policy::And { left, right } => serialize::and(
                &left.serialize_no_witness(ctx),
                &right.serialize_no_witness(ctx),
            ),
            Policy::Or { left, right } => serialize::or(
                &left.serialize_no_witness(ctx),
                &right.serialize_no_witness(ctx),
                None,
            ),
            Policy::Threshold(k, subs) => {
                let Some(k) = serialize::threshold_k(*k, subs.len()) else {
                    return serialize::unsatisfiable(ctx, FailEntropy::ZERO);
                };
                let subs: Vec<N> = subs.iter().map(|s| s.serialize_no_witness(ctx)).collect();
                serialize::threshold(k, &subs, &vec![None; subs.len()])
            }
        }
    }

    /// Return the program commitment of the policy.
    pub fn commit(&self) -> Arc<CommitNode> {
        types::Context::with_context(|ctx| {
            self.serialize_no_witness::<Arc<ConstructNode>>(&ctx)
                .finalize_types()
                .expect("policy has sound types")
        })
    }

    /// Return the CMR of the policy.
    pub fn cmr(&self) -> Cmr {
        types::Context::with_context(|ctx| {
            self.serialize_no_witness::<crate::merkle::cmr::ConstructibleCmr>(&ctx)
                .cmr
        })
    }
}

impl<Pk: SimplicityKey> Policy<Pk> {
    /// Convert a policy using one kind of public key to another
    /// type of public key
    pub fn translate<T, Q, E>(&self, translator: &mut T) -> Result<Policy<Q>, E>
    where
        T: Translator<Pk, Q, E>,
        Q: SimplicityKey,
    {
        Ok(match self {
            Policy::Unsatisfiable(e) => Policy::Unsatisfiable(*e),
            Policy::Trivial => Policy::Trivial,
            Policy::Key(pk) => Policy::Key(translator.pk(pk)?),
            Policy::Sha256(h) => Policy::Sha256(translator.sha256(h)?),
            Policy::After(n) => Policy::After(*n),
            Policy::Older(n) => Policy::Older(*n),
            Policy::Threshold(k, subs) => Policy::Threshold(
                *k,
                subs.iter()
                    .map(|s| s.translate(translator))
                    .collect::<Result<_, _>>()?,
            ),
            Policy::And { left, right } => Policy::And {
                left: Arc::new(left.translate(translator)?),
                right: Arc::new(right.translate(translator)?),
            },
            Policy::Or { left, right } => Policy::Or {
                left: Arc::new(left.translate(translator)?),
                right: Arc::new(right.translate(translator)?),
            },
        })
    }

    /// Flatten out trees of `And`s and `Or`s; eliminate `Trivial` and
    /// `Unsatisfiable`s. Does not reorder any branches; use `.sort`.
    pub fn normalized(self) -> Policy<Pk> {
        match self {
            Policy::And { left, right } => match (&*left, &*right) {
                (Policy::Unsatisfiable(e), _) | (_, Policy::Unsatisfiable(e)) => {
                    Policy::Unsatisfiable(*e)
                }
                (Policy::Trivial, _) => Arc::unwrap_or_clone(right).normalized(),
                (_, Policy::Trivial) => Arc::unwrap_or_clone(left).normalized(),
                _ => Policy::And {
                    left: Arc::new(Arc::unwrap_or_clone(left).normalized()),
                    right: Arc::new(Arc::unwrap_or_clone(right).normalized()),
                },
            },
            Policy::Or { left, right } => match (&*left, &*right) {
                (Policy::Trivial, _) | (_, Policy::Trivial) => Policy::Trivial,
                (Policy::Unsatisfiable(..), _) => Arc::unwrap_or_clone(right).normalized(),
                (_, Policy::Unsatisfiable(..)) => Arc::unwrap_or_clone(left).normalized(),
                _ => Policy::Or {
                    left: Arc::new(Arc::unwrap_or_clone(left).normalized()),
                    right: Arc::new(Arc::unwrap_or_clone(right).normalized()),
                },
            },
            x => x,
        }
    }

    /// "Sort" a policy to bring it into a canonical form to allow comparisons.
    /// Does **not** allow policies to be compared for functional equivalence;
    /// in general this appears to require Gröbner basis techniques that are not
    /// implemented.
    pub fn sorted(mut self) -> Policy<Pk> {
        self.sort();
        self
    }

    fn sort(&mut self) {
        match self {
            Policy::And { left, right } | Policy::Or { left, right } => {
                Arc::make_mut(left).sort();
                Arc::make_mut(right).sort();
                if right > left {
                    mem::swap(left, right);
                }
            }
            Policy::Threshold(_, subs) => {
                subs.iter_mut().for_each(Policy::sort);
                subs.sort();
            }
            _ => {}
        }
    }

    /// Return an iterator over the fragments of the policy.
    pub fn iter(&self) -> PolicyIter<'_, Pk> {
        PolicyIter::new(self)
    }

    /// Return an iterator over the public keys of the policy.
    pub fn iter_pk(&self) -> impl Iterator<Item = Pk> + '_ {
        self.iter().filter_map(|f| match f {
            Policy::Key(k) => Some(k.clone()),
            _ => None,
        })
    }
}

impl<Pk: SimplicityKey> fmt::Debug for Policy<Pk> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Policy::Unsatisfiable(..) => f.write_str("UNSATISFIABLE"),
            Policy::Trivial => f.write_str("TRIVIAL"),
            Policy::Key(pk) => write!(f, "pk({pk})"),
            Policy::After(n) => write!(f, "after({n})"),
            Policy::Older(n) => write!(f, "older({n})"),
            Policy::Sha256(h) => write!(f, "sha256({h})"),
            Policy::And { left, right } => write!(f, "and({left},{right})"),
            Policy::Or { left, right } => write!(f, "or({left},{right})"),
            Policy::Threshold(k, subs) => {
                write!(f, "thresh({k}")?;
                for sub in subs {
                    write!(f, ",{sub:?}")?;
                }
                f.write_str(")")
            }
        }
    }
}

impl<Pk: SimplicityKey> fmt::Display for Policy<Pk> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt::Debug::fmt(self, f)
    }
}

/// Iterator over the fragments of a Simplicity policy.
///
/// The fragments are visited in preorder:
/// We first visit the parent, then the left subtree, then the right subtree.
pub struct PolicyIter<'a, Pk: SimplicityKey> {
    stack: Vec<&'a Policy<Pk>>,
}

impl<'a, Pk: SimplicityKey> PolicyIter<'a, Pk> {
    /// Create an iterator for the given policy.
    pub fn new(policy: &'a Policy<Pk>) -> Self {
        Self {
            stack: vec![policy],
        }
    }
}

impl<'a, Pk: SimplicityKey> Iterator for PolicyIter<'a, Pk> {
    type Item = &'a Policy<Pk>;

    fn next(&mut self) -> Option<Self::Item> {
        let top = self.stack.pop()?;
        match top {
            Policy::And { left, right } | Policy::Or { left, right } => {
                self.stack.extend([right.as_ref(), left.as_ref()]);
            }
            Policy::Threshold(_, children) => self.stack.extend(children.iter().rev()),
            _ => {}
        }
        Some(top)
    }
}
