// SPDX-License-Identifier: MIT OR Apache-2.0

//! Snapshots of partially inferred types for diagnostics.

use crate::dag::{Dag, drain_arc};

use super::{TypeKind, fmt_type_dag};

use std::fmt;
use std::sync::Arc;

/// An incomplete type bound for use in error messages.
#[derive(Clone)]
pub enum Incomplete {
    /// A free variable.
    Free(String),
    /// A reference back to an ancestor in the type.
    Cycle,
    /// A sum of two types.
    Sum(Arc<Incomplete>, Arc<Incomplete>),
    /// A product of two types.
    Product(Arc<Incomplete>, Arc<Incomplete>),
    /// A complete type, including unit.
    Final(Arc<super::Final>),
}

impl_dag_like!(impl [] &'_ Incomplete => Incomplete {
    self => self;
    match *self {
        Incomplete::Free(_) | Incomplete::Cycle | Incomplete::Final(_) => Dag::Nullary,
        Incomplete::Sum(l, r) | Incomplete::Product(l, r) => Dag::Binary(l, r),
    }
});

impl_fmt_delegate!(Debug => Display for Incomplete);

impl fmt::Display for Incomplete {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt_type_dag(self, true, f, |node, f| {
            match node {
                Incomplete::Free(name) => f.write_str(name)?,
                Incomplete::Cycle => f.write_str("<self-reference>")?,
                Incomplete::Final(ty) => ty.fmt(f)?,
                Incomplete::Sum(left, _) if left.is_unit() => return Ok(TypeKind::Optional),
                Incomplete::Sum(..) => return Ok(TypeKind::Sum),
                Incomplete::Product(..) => return Ok(TypeKind::Product),
            }
            Ok(TypeKind::Leaf)
        })
    }
}

impl Drop for Incomplete {
    fn drop(&mut self) {
        drain_arc(self, |node| match node {
            Incomplete::Sum(l, r) | Incomplete::Product(l, r) => {
                let leaf = Arc::new(Incomplete::Cycle);
                Dag::Binary(
                    std::mem::replace(l, Arc::clone(&leaf)),
                    std::mem::replace(r, leaf),
                )
            }
            _ => Dag::Nullary,
        });
    }
}

impl Incomplete {
    /// Check whether the current bound is unit.
    pub fn is_unit(&self) -> bool {
        matches!(self, Self::Final(ty) if ty.is_unit())
    }
}
