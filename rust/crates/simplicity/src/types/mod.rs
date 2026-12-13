// SPDX-License-Identifier: MIT OR Apache-2.0

//! Simplicity types, type inference and finalization.

pub mod arrow;
mod context;
mod final_data;
mod incomplete;

use std::fmt;
use std::sync::Arc;

use crate::Tmr;
use crate::dag::{DagLike, NoSharing};

pub use self::arrow::{Arrow, FinalArrow};
pub use self::context::{BoundRef, Context};
pub use self::final_data::{CompleteBound, Final, TypeTooLargeError};
pub use self::incomplete::Incomplete;

/// Source or target type of a Simplicity expression.
#[derive(Clone)]
pub struct Type<'brand> {
    ctx: Context<'brand>,
    index: usize,
}

impl<'brand> Type<'brand> {
    /// Create a free type variable with the given name.
    pub fn free(ctx: &Context<'brand>, name: String) -> Self {
        Self::wrap(ctx, ctx.alloc_free(name))
    }

    /// Create the unit type.
    pub fn unit(ctx: &Context<'brand>) -> Self {
        Self::wrap(ctx, ctx.alloc_unit())
    }

    /// Create the type `2^(2^n)` for the given `n`.
    pub fn two_two_n(ctx: &Context<'brand>, n: usize) -> Self {
        Self::complete(ctx, Final::nth_power_of_2(n))
    }

    /// Create the sum of the given `left` and `right` types.
    pub fn sum(ctx: &Context<'brand>, left: Self, right: Self) -> Self {
        Self::wrap(ctx, ctx.alloc_sum(left, right))
    }

    /// Create the product of the given `left` and `right` types.
    pub fn product(ctx: &Context<'brand>, left: Self, right: Self) -> Self {
        Self::wrap(ctx, ctx.alloc_product(left, right))
    }

    /// Create a complete type.
    pub fn complete(ctx: &Context<'brand>, final_data: Arc<Final>) -> Self {
        Self::wrap(ctx, ctx.alloc_complete(final_data))
    }

    /// Clone the handle without copying the underlying type.
    pub fn shallow_clone(&self) -> Self {
        self.clone()
    }

    /// Return the type Merkle root if the type is complete.
    pub fn tmr(&self) -> Option<Tmr> {
        self.final_data().map(|data| data.tmr())
    }

    /// Return the finalized type if it is already known.
    pub fn final_data(&self) -> Option<Arc<Final>> {
        self.ctx.final_data(self.index)
    }

    /// Whether this type is known to be final.
    pub fn is_final(&self) -> bool {
        self.final_data().is_some()
    }

    /// Snapshot the current bounds for an error message.
    pub fn to_incomplete(&self) -> Arc<Incomplete> {
        self.ctx.to_incomplete(self.index)
    }

    /// Finalize the type, defaulting free variables to unit.
    pub fn finalize(&self) -> Result<Arc<Final>, Error> {
        self.ctx.finalize(self.index)
    }

    /// Return the word types `2^(2^i)` for `i` in `0..n`.
    pub fn powers_of_two(ctx: &Context<'brand>, n: usize) -> Vec<Self> {
        let unit = Self::unit(ctx);
        let bit = Self::sum(ctx, unit.clone(), unit);

        std::iter::successors(Some(bit), |ty| {
            Some(Self::product(ctx, ty.clone(), ty.clone()))
        })
        .take(n)
        .collect()
    }

    fn wrap(ctx: &Context<'brand>, bound: BoundRef<'brand>) -> Self {
        Self {
            ctx: ctx.clone(),
            index: bound.index,
        }
    }

    fn fmt_bound(&self, f: &mut fmt::Formatter, debug: bool) -> fmt::Result {
        fmt_type_dag(
            (&self.ctx, self.ctx.root_ref(self.index)),
            true,
            f,
            |(ctx, bound), f| {
                match ctx.get(bound.index) {
                    Bound::Free(name) => f.write_str(&name)?,
                    Bound::Complete(ty) if debug => fmt::Debug::fmt(&ty, f)?,
                    Bound::Complete(ty) => fmt::Display::fmt(&ty, f)?,
                    Bound::Sum(..) => return Ok(TypeKind::Sum),
                    Bound::Product(..) => return Ok(TypeKind::Product),
                }
                Ok(TypeKind::Leaf)
            },
        )
    }
}

impl fmt::Debug for Type<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.fmt_bound(f, true)
    }
}

impl fmt::Display for Type<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.fmt_bound(f, false)
    }
}

/// A type constraint or finalization failed.
#[non_exhaustive]
#[derive(Clone, Debug)]
pub enum Error {
    /// A new constraint conflicts with an existing bound.
    Bind {
        existing_bound: Arc<Incomplete>,
        new_bound: Arc<Incomplete>,
        hint: &'static str,
    },
    /// Two complete types differ and cannot be unified.
    CompleteTypeMismatch {
        type1: Arc<Final>,
        type2: Arc<Final>,
        hint: &'static str,
    },
    /// A type contains itself and would have infinite size.
    OccursCheck { infinite_bound: Arc<Incomplete> },
    /// The nodes belong to different inference contexts.
    InferenceContextMismatch,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::Bind {
                existing_bound,
                new_bound,
                hint,
            } => {
                write!(
                    f,
                    "failed to apply bound `{new_bound}` to existing bound `{existing_bound}`: {hint}"
                )
            }
            Error::CompleteTypeMismatch { type1, type2, hint } => {
                write!(
                    f,
                    "attempted to unify unequal types `{type1}` and `{type2}`: {hint}"
                )
            }
            Error::OccursCheck { infinite_bound } => {
                write!(f, "infinitely-sized type {infinite_bound}")
            }
            Error::InferenceContextMismatch => {
                f.write_str("attempted to combine two nodes with different type inference contexts")
            }
        }
    }
}

impl std::error::Error for Error {}

/// The state of a [`Type`] based on all constraints currently imposed on it.
#[derive(Clone)]
enum Bound {
    Free(String),
    Complete(Arc<Final>),
    Sum(usize, usize),
    Product(usize, usize),
}

enum TypeKind {
    Leaf,
    Optional,
    Sum,
    Product,
}

fn fmt_type_dag<D: DagLike + Clone>(
    root: D,
    bounded: bool,
    f: &mut fmt::Formatter,
    mut classify: impl FnMut(&D, &mut fmt::Formatter) -> Result<TypeKind, fmt::Error>,
) -> fmt::Result {
    const MAX_DISPLAY_DEPTH: usize = 64;
    const MAX_DISPLAY_LENGTH: usize = 10_000;
    let mut skip_unit = false;

    for data in root.verbose_pre_order_iter::<NoSharing>(bounded.then_some(MAX_DISPLAY_DEPTH)) {
        if bounded && data.index > MAX_DISPLAY_LENGTH {
            return write!(f, "... [truncated type after {MAX_DISPLAY_LENGTH} nodes]");
        }
        if bounded && data.depth == MAX_DISPLAY_DEPTH {
            if data.n_children_yielded == 0 {
                f.write_str("...")?;
            }
            continue;
        }
        if std::mem::take(&mut skip_unit) {
            continue;
        }

        let kind = classify(&data.node, f)?;
        match (kind, data.n_children_yielded) {
            (TypeKind::Optional, 0) => skip_unit = true,
            (TypeKind::Optional, 2) => f.write_str("?")?,
            (TypeKind::Sum | TypeKind::Product, 0) if data.index > 0 => {
                f.write_str("(")?;
            }
            (TypeKind::Sum | TypeKind::Product, 2) if data.index > 0 => {
                f.write_str(")")?;
            }
            (TypeKind::Sum, 1) => f.write_str(" + ")?,
            (TypeKind::Product, 1) => f.write_str(" × ")?,
            _ => {}
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::jet::Core;
    use crate::node::{ConstructNode, CoreConstructible as _};

    #[test]
    fn inference_and_jet_checks() {
        Context::with_context(|ctx| {
            let unit = Arc::<ConstructNode>::unit(&ctx);
            let take_unit = Arc::<ConstructNode>::take(&unit);

            Arc::<ConstructNode>::comp(&unit, &unit).unwrap();
            Arc::<ConstructNode>::pair(&unit, &take_unit).unwrap_err();
            Arc::<ConstructNode>::pair(&unit, &take_unit).unwrap_err();

            let _ = Arc::<ConstructNode>::jet(&ctx, &Core::Add32);
            let _ = Arc::<ConstructNode>::jet(&ctx, &Core::Subtract32);
        });

        Context::with_context(|ctx| {
            let iden = Arc::<ConstructNode>::iden(&ctx);
            let case =
                Arc::<ConstructNode>::case(&iden, &Arc::<ConstructNode>::drop_(&iden)).unwrap();

            let _ = format!("{:?}", case.arrow().source);
        });
    }

    #[cfg(feature = "elements")]
    #[test]
    #[should_panic(expected = "mixed jet types in context")]
    fn check_jet_different_types_panics() {
        Context::with_context(|ctx| {
            let _ = Arc::<ConstructNode>::jet(&ctx, &Core::Add32);
            let _ = Arc::<ConstructNode>::jet(&ctx, &crate::jet::Elements::Add32);
        });
    }
}
