// SPDX-License-Identifier: MIT OR Apache-2.0

//! "Finalized" Incomplete Type Data for error messages.

use crate::dag::{Dag, DagLike, NoSharing};

use super::{MAX_DISPLAY_DEPTH, MAX_DISPLAY_LENGTH};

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

impl DagLike for &'_ Incomplete {
    type Node = Incomplete;
    fn data(&self) -> &Incomplete {
        self
    }
    fn as_dag_node(&self) -> Dag<Self> {
        match *self {
            Incomplete::Free(_) | Incomplete::Cycle | Incomplete::Final(_) => Dag::Nullary,
            Incomplete::Sum(l, r) | Incomplete::Product(l, r) => Dag::Binary(l, r),
        }
    }
}

impl fmt::Debug for Incomplete {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

impl fmt::Display for Incomplete {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let mut skip_next = false;
        for data in self.verbose_pre_order_iter::<NoSharing>(Some(MAX_DISPLAY_DEPTH)) {
            if data.index > MAX_DISPLAY_LENGTH {
                return write!(f, "... [truncated type after {} nodes]", MAX_DISPLAY_LENGTH);
            }
            if data.depth == MAX_DISPLAY_DEPTH {
                if data.n_children_yielded == 0 {
                    f.write_str("...")?;
                }
                continue;
            }
            if std::mem::take(&mut skip_next) {
                continue;
            }
            match (data.node, data.n_children_yielded) {
                (Incomplete::Free(s), _) => f.write_str(s)?,
                (Incomplete::Cycle, _) => f.write_str("<self-reference>")?,
                (Incomplete::Final(fnl), _) => fnl.fmt(f)?,
                (Incomplete::Sum(l, _), 0) if l.is_unit() => skip_next = true,
                (Incomplete::Sum(l, _), 1) if l.is_unit() => {}
                (Incomplete::Sum(l, _), 2) if l.is_unit() => f.write_str("?")?,
                (Incomplete::Sum(..) | Incomplete::Product(..), 0) if data.index > 0 => {
                    f.write_str("(")?;
                }
                (Incomplete::Sum(..) | Incomplete::Product(..), 2) if data.index > 0 => {
                    f.write_str(")")?;
                }
                (Incomplete::Sum(..), 1) => f.write_str(" + ")?,
                (Incomplete::Product(..), 1) => f.write_str(" × ")?,
                _ => {}
            }
        }
        Ok(())
    }
}

impl Drop for Incomplete {
    fn drop(&mut self) {
        fn detach(node: &mut Incomplete, stack: &mut Vec<Arc<Incomplete>>) {
            if let Incomplete::Sum(l, r) | Incomplete::Product(l, r) = node {
                let leaf = Arc::new(Incomplete::Cycle);
                stack.push(std::mem::replace(l, Arc::clone(&leaf)));
                stack.push(std::mem::replace(r, leaf));
            }
        }
        let mut stack = Vec::new();
        detach(self, &mut stack);
        while let Some(child) = stack.pop() {
            if let Some(mut child) = Arc::into_inner(child) {
                detach(&mut child, &mut stack);
            }
        }
    }
}

impl Incomplete {
    /// Whether this "incomplete bound" is the unit type.
    pub fn is_unit(&self) -> bool {
        matches!(self, Incomplete::Final(fnl) if fnl.is_unit())
    }
}
