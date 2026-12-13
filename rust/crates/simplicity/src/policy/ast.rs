// SPDX-License-Identifier: MIT OR Apache-2.0

//! Spending conditions and transformations on policy trees.

use std::sync::Arc;
use std::{fmt, mem};

use crate::node::{ConstructNode, CoreConstructible};
use crate::policy::serialize;
use crate::{Cmr, CommitNode, FailEntropy, SimplicityKey, ToXOnlyPubkey, Translator, types};

/// A tree of conditions for spending a Simplicity output.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Policy<Pk: SimplicityKey> {
    /// Always fail with the given entropy.
    Unsatisfiable(FailEntropy),
    /// Always succeed.
    Trivial,
    /// Provide a signature for this key and the transaction digest.
    Key(Pk),
    /// Require an absolute block height.
    After(u32),
    /// Require a relative block distance.
    Older(u16),
    /// Provide a 32-byte preimage of this SHA-256 hash.
    Sha256(Pk::Sha256),
    /// Satisfy both branches.
    And { left: Arc<Self>, right: Arc<Self> },
    /// Select one branch to satisfy.
    Or { left: Arc<Self>, right: Arc<Self> },
    /// Select exactly `k` subpolicies to satisfy.
    Threshold(usize, Vec<Self>),
}

impl<Pk: ToXOnlyPubkey> Policy<Pk> {
    /// Return the program commitment of the policy.
    pub fn commit(&self) -> Arc<CommitNode> {
        types::Context::with_context(|ctx| {
            self.to_construct(&ctx)
                .finalize_types()
                .expect("policy has sound types")
        })
    }

    /// Return the CMR of the policy.
    pub fn cmr(&self) -> Cmr {
        types::Context::with_context(|ctx| self.to_construct(&ctx).cmr())
    }

    fn to_construct<'brand>(&self, ctx: &types::Context<'brand>) -> Arc<ConstructNode<'brand>> {
        type N<'b> = Arc<ConstructNode<'b>>;

        match self {
            Self::Unsatisfiable(e) => N::fail(ctx, *e),
            Self::Trivial => N::unit(ctx),
            Self::After(n) => serialize::after(ctx, *n),
            Self::Older(n) => serialize::older(ctx, *n),
            Self::Key(k) => serialize::key(ctx, k, None),
            Self::Sha256(h) => serialize::sha256::<Pk, _, _>(ctx, h, None),
            Self::And { left, right } => N::comp(&left.to_construct(ctx), &right.to_construct(ctx))
                .expect("consistent types"),
            Self::Or { left, right } => {
                serialize::or(&left.to_construct(ctx), &right.to_construct(ctx), None)
            }
            Self::Threshold(k, subs) => {
                let Some(k) = serialize::threshold_k(*k, subs.len()) else {
                    return N::fail(ctx, FailEntropy::ZERO);
                };

                let branches: Vec<_> = subs.iter().map(|sub| sub.to_construct(ctx)).collect();
                serialize::threshold(k, &branches, std::iter::repeat(None))
            }
        }
    }
}

impl<Pk: SimplicityKey> Policy<Pk> {
    /// Translate all keys and hashes while preserving the policy tree.
    pub fn translate<T, Q, E>(&self, translator: &mut T) -> Result<Policy<Q>, E>
    where
        T: Translator<Pk, Q, E>,
        Q: SimplicityKey,
    {
        Ok(match self {
            Self::Unsatisfiable(e) => Policy::Unsatisfiable(*e),
            Self::Trivial => Policy::Trivial,
            Self::Key(pk) => Policy::Key(translator.pk(pk)?),
            Self::Sha256(h) => Policy::Sha256(translator.sha256(h)?),
            Self::After(n) => Policy::After(*n),
            Self::Older(n) => Policy::Older(*n),
            Self::Threshold(k, subs) => Policy::Threshold(
                *k,
                subs.iter()
                    .map(|s| s.translate(translator))
                    .collect::<Result<_, _>>()?,
            ),
            Self::And { left, right } => Policy::And {
                left: Arc::new(left.translate(translator)?),
                right: Arc::new(right.translate(translator)?),
            },
            Self::Or { left, right } => Policy::Or {
                left: Arc::new(left.translate(translator)?),
                right: Arc::new(right.translate(translator)?),
            },
        })
    }

    /// Simplify conjunctions and disjunctions with trivial or unsatisfiable branches.
    pub fn normalized(self) -> Self {
        let normalize = |p: Arc<Self>| Arc::unwrap_or_clone(p).normalized();

        match self {
            Self::And { left, right } => match (&*left, &*right) {
                (Self::Unsatisfiable(e), _) | (_, Self::Unsatisfiable(e)) => {
                    Self::Unsatisfiable(*e)
                }
                (Self::Trivial, _) => normalize(right),
                (_, Self::Trivial) => normalize(left),
                _ => Self::And {
                    left: Arc::new(normalize(left)),
                    right: Arc::new(normalize(right)),
                },
            },
            Self::Or { left, right } => match (&*left, &*right) {
                (Self::Trivial, _) | (_, Self::Trivial) => Self::Trivial,
                (Self::Unsatisfiable(..), _) => normalize(right),
                (_, Self::Unsatisfiable(..)) => normalize(left),
                _ => Self::Or {
                    left: Arc::new(normalize(left)),
                    right: Arc::new(normalize(right)),
                },
            },
            x => x,
        }
    }

    /// Sort branches recursively for canonical comparisons.
    pub fn sorted(mut self) -> Self {
        self.sort();
        self
    }

    /// Visit fragments in left-to-right preorder.
    pub fn iter(&self) -> PolicyIter<'_, Pk> {
        PolicyIter::new(self)
    }

    /// Visit public keys in policy order, including duplicates.
    pub fn iter_pk(&self) -> impl Iterator<Item = Pk> + '_ {
        self.iter().filter_map(|f| match f {
            Self::Key(k) => Some(k.clone()),
            _ => None,
        })
    }

    fn sort(&mut self) {
        match self {
            Self::And { left, right } | Self::Or { left, right } => {
                Arc::make_mut(left).sort();
                Arc::make_mut(right).sort();
                if right > left {
                    mem::swap(left, right);
                }
            }
            Self::Threshold(_, subs) => {
                subs.iter_mut().for_each(Self::sort);
                subs.sort();
            }
            _ => {}
        }
    }
}

impl<Pk: SimplicityKey> fmt::Debug for Policy<Pk> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Unsatisfiable(..) => f.write_str("UNSATISFIABLE"),
            Self::Trivial => f.write_str("TRIVIAL"),
            Self::Key(pk) => write!(f, "pk({pk})"),
            Self::After(n) => write!(f, "after({n})"),
            Self::Older(n) => write!(f, "older({n})"),
            Self::Sha256(h) => write!(f, "sha256({h})"),
            Self::And { left, right } => write!(f, "and({left},{right})"),
            Self::Or { left, right } => write!(f, "or({left},{right})"),
            Self::Threshold(k, subs) => {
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
