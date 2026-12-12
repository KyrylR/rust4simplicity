// SPDX-License-Identifier: MIT OR Apache-2.0

//! Types and Type Inference

use crate::Tmr;
use crate::dag::{DagLike, NoSharing};

use std::fmt;
use std::sync::Arc;

pub mod arrow;
mod context;
mod final_data;
mod incomplete;

pub use arrow::{Arrow, FinalArrow};
pub use context::{BoundRef, Context};
pub use final_data::{CompleteBound, Final, TypeTooLargeError};
pub use incomplete::Incomplete;

/// Error type for simplicity
#[non_exhaustive]
#[derive(Clone, Debug)]
pub enum Error {
    /// An attempt to bind a type conflicted with an existing bound on the type
    Bind {
        existing_bound: Arc<Incomplete>,
        new_bound: Arc<Incomplete>,
        hint: &'static str,
    },
    /// Two unequal complete types were attempted to be unified
    CompleteTypeMismatch {
        type1: Arc<Final>,
        type2: Arc<Final>,
        hint: &'static str,
    },
    /// A type is recursive (i.e., occurs within itself), violating the "occurs check"
    OccursCheck { infinite_bound: Arc<Incomplete> },
    /// Attempted to combine two nodes which had different type inference contexts.
    InferenceContextMismatch,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::Bind {
                existing_bound,
                new_bound,
                hint,
            } => write!(
                f,
                "failed to apply bound `{new_bound}` to existing bound `{existing_bound}`: {hint}"
            ),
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

/// Source or target type of a Simplicity expression.
#[derive(Clone)]
pub struct Type<'brand> {
    ctx: Context<'brand>,
    index: usize,
}

impl<'brand> Type<'brand> {
    fn wrap(ctx: &Context<'brand>, bound: BoundRef<'brand>) -> Self {
        Type {
            ctx: ctx.clone(),
            index: bound.index,
        }
    }

    /// Return an unbound type with the given name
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

    /// Cheap handle clone of the `Type`.
    pub fn shallow_clone(&self) -> Self {
        self.clone()
    }

    /// Accessor for the TMR of this type, if it is final
    pub fn tmr(&self) -> Option<Tmr> {
        self.final_data().map(|data| data.tmr())
    }

    /// Accessor for the data of this type, if it is complete
    pub fn final_data(&self) -> Option<Arc<Final>> {
        match self.ctx.get(self.index) {
            Bound::Complete(data) => Some(data),
            _ => None,
        }
    }

    /// Whether this type is known to be final.
    pub fn is_final(&self) -> bool {
        self.final_data().is_some()
    }

    /// Converts a type as-is to an `Incomplete` type for use in an error.
    pub fn to_incomplete(&self) -> Arc<Incomplete> {
        self.ctx.to_incomplete(self.index)
    }

    /// Attempts to finalize the type.
    pub fn finalize(&self) -> Result<Arc<Final>, Error> {
        self.ctx.finalize(self.index)
    }

    /// Return a vector containing the types 2^(2^i) for i from 0 to n-1.
    pub fn powers_of_two(ctx: &Context<'brand>, n: usize) -> Vec<Self> {
        let mut ret = Vec::with_capacity(n);
        let unit = Type::unit(ctx);
        let mut two = Type::sum(ctx, unit.clone(), unit);
        for _ in 0..n {
            ret.push(two.clone());
            two = Type::product(ctx, two.clone(), two);
        }
        ret
    }

    fn fmt_bound(&self, f: &mut fmt::Formatter, debug: bool) -> fmt::Result {
        let root = self.ctx.root_ref(self.index);
        for data in (&self.ctx, root).verbose_pre_order_iter::<NoSharing>(Some(MAX_DISPLAY_DEPTH)) {
            if data.index > MAX_DISPLAY_LENGTH {
                return write!(f, "... [truncated type after {} nodes]", MAX_DISPLAY_LENGTH);
            }
            if data.depth == MAX_DISPLAY_DEPTH {
                if data.n_children_yielded == 0 {
                    f.write_str("...")?;
                }
                continue;
            }
            match (data.node.0.get(data.node.1.index), data.n_children_yielded) {
                (Bound::Free(s), _) => f.write_str(&s)?,
                (Bound::Complete(c), _) if debug => fmt::Debug::fmt(&c, f)?,
                (Bound::Complete(c), _) => fmt::Display::fmt(&c, f)?,
                (Bound::Sum(..) | Bound::Product(..), 0) if data.index > 0 => f.write_str("(")?,
                (Bound::Sum(..) | Bound::Product(..), 2) if data.index > 0 => f.write_str(")")?,
                (Bound::Sum(..), 1) => f.write_str(" + ")?,
                (Bound::Product(..), 1) => f.write_str(" × ")?,
                _ => {}
            }
        }
        Ok(())
    }
}

const MAX_DISPLAY_DEPTH: usize = 64;
const MAX_DISPLAY_LENGTH: usize = 10000;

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

#[cfg(test)]
mod tests {
    use super::*;

    use crate::jet::Core;
    use crate::node::{ConstructNode, CoreConstructible as _};

    #[test]
    fn inference_failure() {
        Context::with_context(|ctx| {
            // unit: A -> 1
            let unit = Arc::<ConstructNode>::unit(&ctx); // 1 -> 1

            // Force unit to be 1->1
            Arc::<ConstructNode>::comp(&unit, &unit).unwrap();

            // take unit: 1 * B -> 1
            let take_unit = Arc::<ConstructNode>::take(&unit); // 1*1 -> 1

            // Pair will try to unify 1 and 1*B
            Arc::<ConstructNode>::pair(&unit, &take_unit).unwrap_err();
            // Trying to do it again should not work.
            Arc::<ConstructNode>::pair(&unit, &take_unit).unwrap_err();
        });
    }

    #[test]
    fn memory_leak() {
        Context::with_context(|ctx| {
            let iden = Arc::<ConstructNode>::iden(&ctx);
            let drop = Arc::<ConstructNode>::drop_(&iden);
            let case = Arc::<ConstructNode>::case(&iden, &drop).unwrap();

            let _ = format!("{:?}", case.arrow().source);
        });
    }

    #[test]
    fn check_jet_same_type_ok() {
        Context::with_context(|ctx| {
            let _ = Arc::<ConstructNode>::jet(&ctx, &Core::Add32);
            let _ = Arc::<ConstructNode>::jet(&ctx, &Core::Subtract32);
        });
    }

    #[cfg(feature = "elements")]
    #[test]
    #[should_panic(expected = "mixed jet types in context")]
    fn check_jet_different_types_panics() {
        use crate::jet::Elements;

        Context::with_context(|ctx| {
            let _ = Arc::<ConstructNode>::jet(&ctx, &Core::Add32);
            let _ = Arc::<ConstructNode>::jet(&ctx, &Elements::Add32);
        });
    }
}
