// SPDX-License-Identifier: MIT OR Apache-2.0

//! "Finalized" Incomplete Type Data for error messages.

use crate::dag::{Dag, drain_arc};

use super::{TypeKind, fmt_type_dag};

use std::fmt;
use std::sync::Arc;

/// An incomplete type bound for use in error messages.
#[derive(Clone)]
pub enum Incomplete {
    /// A free variable.
    Free(String),
    /// A type containing this type.
    Cycle,
    /// A sum of two other types
    Sum(Arc<Incomplete>, Arc<Incomplete>),
    /// A product of two other types
    Product(Arc<Incomplete>, Arc<Incomplete>),
    /// A complete type (including unit)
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
            Ok(match node {
                Incomplete::Free(s) => {
                    f.write_str(s)?;
                    TypeKind::Leaf
                }
                Incomplete::Cycle => {
                    f.write_str("<self-reference>")?;
                    TypeKind::Leaf
                }
                Incomplete::Final(fnl) => {
                    fnl.fmt(f)?;
                    TypeKind::Leaf
                }
                Incomplete::Sum(l, _) => TypeKind::Sum {
                    optional: l.is_unit(),
                },
                Incomplete::Product(..) => TypeKind::Product,
            })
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
    /// Whether this "incomplete bound" is the unit type.
    pub fn is_unit(&self) -> bool {
        matches!(self, Incomplete::Final(fnl) if fnl.is_unit())
    }
}
