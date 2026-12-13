// SPDX-License-Identifier: MIT OR Apache-2.0

//! Type inference uses a flat union-find table and rolls back failed constraints.

use std::any::TypeId;
use std::collections::HashMap;
use std::collections::hash_map::Entry::{Occupied, Vacant};
use std::marker::PhantomData;
use std::sync::{Arc, Mutex, MutexGuard};
use std::{fmt, mem};

use ghost_cell::GhostToken;

use super::{Bound, CompleteBound, Error, Final, Incomplete, Type};
use crate::dag::Dag;
use crate::jet::Jet;

type InvariantLifetime<'brand> = PhantomData<fn(&'brand ()) -> &'brand ()>;

/// A shared handle to a type inference context.
#[derive(Clone)]
pub struct Context<'brand> {
    inner: Arc<Mutex<ContextInner<'brand>>>,
}

impl<'brand> Context<'brand> {
    /// Run `fun` in a fresh inference context scoped to this call.
    pub fn with_context<R, F: for<'new_brand> FnOnce(Context<'new_brand>) -> R>(fun: F) -> R {
        GhostToken::new(|token| fun(Context::new(token)))
    }

    /// Create an empty context with the supplied lifetime brand.
    pub fn new(token: GhostToken<'brand>) -> Self {
        Context {
            inner: Arc::new(Mutex::new(ContextInner {
                _token: token,
                slab: vec![],
                jet_type: None,
            })),
        }
    }

    /// Allocate a named free variable.
    pub fn alloc_free(&self, name: String) -> BoundRef<'brand> {
        self.alloc(Bound::Free(name))
    }

    /// Allocate a unit bound.
    pub fn alloc_unit(&self) -> BoundRef<'brand> {
        self.alloc_complete(Final::unit())
    }

    /// Allocate a bound for a finalized type.
    pub fn alloc_complete(&self, data: Arc<Final>) -> BoundRef<'brand> {
        self.alloc(Bound::Complete(data))
    }

    /// Allocate a sum bound, finalizing it if both children are complete.
    pub fn alloc_sum(&self, left: Type<'brand>, right: Type<'brand>) -> BoundRef<'brand> {
        self.alloc_pair(Bound::Sum(left.index, right.index))
    }

    /// Allocate a product bound, finalizing it if both children are complete.
    pub fn alloc_product(&self, left: Type<'brand>, right: Type<'brand>) -> BoundRef<'brand> {
        self.alloc_pair(Bound::Product(left.index, right.index))
    }

    /// Clone the handle to this context.
    pub fn shallow_clone(&self) -> Self {
        self.clone()
    }

    /// Check that both handles refer to the same context.
    pub fn check_eq(&self, other: &Self) -> Result<(), Error> {
        (self == other)
            .then_some(())
            .ok_or(Error::InferenceContextMismatch)
    }

    /// Asserts that all jets in this context have the same concrete type.
    pub fn check_jet(&self, jet: &dyn Jet) {
        let id = jet.as_any().type_id();
        let mut table = self.lock();
        assert!(
            *table.jet_type.get_or_insert(id) == id,
            "mixed jet types in context"
        );
    }

    /// Constrain `existing` to the product of `prod_l` and `prod_r`.
    pub fn bind_product(
        &self,
        existing: &Type<'brand>,
        prod_l: &Type<'brand>,
        prod_r: &Type<'brand>,
        hint: &'static str,
    ) -> Result<(), Error> {
        self.lock().solve(
            Constraint::Bind(existing.index, Bound::Product(prod_l.index, prod_r.index)),
            hint,
        )
    }

    /// Unify two types, restoring all previous bounds on failure.
    pub fn unify(
        &self,
        ty1: &Type<'brand>,
        ty2: &Type<'brand>,
        hint: &'static str,
    ) -> Result<(), Error> {
        self.lock()
            .solve(Constraint::Unify(ty1.index, ty2.index), hint)
    }

    pub(super) fn get(&self, idx: usize) -> Bound {
        self.lock().bound(idx).clone()
    }

    pub(super) fn final_data(&self, idx: usize) -> Option<Arc<Final>> {
        self.lock().complete(idx).cloned()
    }

    pub(super) fn root_ref(&self, idx: usize) -> BoundRef<'brand> {
        BoundRef::new(self.lock().find(idx))
    }

    pub(super) fn to_incomplete(&self, idx: usize) -> Arc<Incomplete> {
        self.lock().incomplete(idx)
    }

    pub(super) fn finalize(&self, idx: usize) -> Result<Arc<Final>, Error> {
        self.lock().finalize(idx)
    }

    fn alloc(&self, bound: Bound) -> BoundRef<'brand> {
        BoundRef::new(self.lock().alloc_bound(bound))
    }

    fn alloc_pair(&self, pair: Bound) -> BoundRef<'brand> {
        let mut table = self.lock();
        let bound = table.complete_pair(&pair).map_or(pair, Bound::Complete);
        BoundRef::new(table.alloc_bound(bound))
    }

    fn lock(&self) -> MutexGuard<'_, ContextInner<'brand>> {
        self.inner.lock().unwrap()
    }
}

impl fmt::Debug for Context<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "inference_ctx_{:08x}", Arc::as_ptr(&self.inner) as usize)
    }
}

impl PartialEq for Context<'_> {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.inner, &other.inner)
    }
}

impl Eq for Context<'_> {}

/// Handle to an allocated type bound inside a [`Context`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BoundRef<'brand> {
    phantom: InvariantLifetime<'brand>,
    pub(super) index: usize,
}

impl<'brand> BoundRef<'brand> {
    /// Creates an occurs-check identifier for this bound.
    pub fn occurs_check_id(&self) -> OccursCheckId<'brand> {
        OccursCheckId {
            phantom: PhantomData,
            index: self.index,
        }
    }

    fn new(index: usize) -> Self {
        Self {
            phantom: PhantomData,
            index,
        }
    }
}

impl_dag_like!(impl ['brand] (&'_ Context<'brand>, BoundRef<'brand>) => BoundRef<'brand> {
    self => &self.1;
    let lock = self.0.lock();
    let root = lock.find(self.1.index);
    match lock.children(root) {
        None => Dag::Nullary,
        Some((l, r)) => Dag::Binary((self.0, BoundRef::new(l)), (self.0, BoundRef::new(r))),
    }
});

#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub struct OccursCheckId<'brand> {
    phantom: InvariantLifetime<'brand>,
    index: usize,
}

struct Entry {
    parent: usize,
    rank: usize,
    bound: Bound,
}

struct ContextInner<'brand> {
    _token: GhostToken<'brand>,
    slab: Vec<Entry>,
    jet_type: Option<TypeId>,
}

enum Constraint {
    Unify(usize, usize),
    Bind(usize, Bound),
    Finish(usize, Option<Arc<Final>>),
}

enum Undo {
    Link { child: usize, bumped: bool },
    Bound(usize, Bound),
}

impl ContextInner<'_> {
    fn alloc_bound(&mut self, bound: Bound) -> usize {
        let parent = self.slab.len();
        self.slab.push(Entry {
            parent,
            rank: 0,
            bound,
        });
        parent
    }

    // Union by rank bounds the height.
    // Read-only lookup keeps every parent change in the undo log, even when building an error.
    fn find(&self, mut x: usize) -> usize {
        while self.slab[x].parent != x {
            x = self.slab[x].parent;
        }
        x
    }

    fn children(&self, root: usize) -> Option<(usize, usize)> {
        match self.slab[root].bound {
            Bound::Sum(l, r) | Bound::Product(l, r) => Some((self.find(l), self.find(r))),
            _ => None,
        }
    }

    fn bound(&self, index: usize) -> &Bound {
        &self.slab[self.find(index)].bound
    }

    fn complete(&self, index: usize) -> Option<&Arc<Final>> {
        match self.bound(index) {
            Bound::Complete(ty) => Some(ty),
            _ => None,
        }
    }

    fn complete_pair(&self, pair: &Bound) -> Option<Arc<Final>> {
        let child = |index| self.complete(index).cloned();
        match *pair {
            Bound::Sum(l, r) => Some(Final::sum(child(l)?, child(r)?)),
            Bound::Product(l, r) => Some(Final::product(child(l)?, child(r)?)),
            _ => None,
        }
    }

    fn unify_pair(&mut self, x: usize, y: usize, undo: &mut Vec<Undo>) -> Option<(usize, Bound)> {
        let (mut root, mut child) = (self.find(x), self.find(y));
        if root == child {
            return None;
        }

        if self.slab[root].rank < self.slab[child].rank {
            mem::swap(&mut root, &mut child);
        }

        let bumped = self.slab[root].rank == self.slab[child].rank;
        undo.push(Undo::Link { child, bumped });
        self.slab[root].rank += usize::from(bumped);
        self.slab[child].parent = root;

        Some((root, self.slab[child].bound.clone()))
    }

    fn replace_bound(&mut self, root: usize, bound: Bound, undo: &mut Vec<Undo>) {
        let old = mem::replace(&mut self.slab[root].bound, bound);
        undo.push(Undo::Bound(root, old));
    }

    fn rollback(&mut self, undo: Vec<Undo>) {
        for change in undo.into_iter().rev() {
            match change {
                Undo::Link { child, bumped } => {
                    let parent = self.slab[child].parent;
                    self.slab[parent].rank -= usize::from(bumped);
                    self.slab[child].parent = child;
                }
                Undo::Bound(i, old) => self.slab[i].bound = old,
            }
        }
    }

    fn solve(&mut self, first: Constraint, hint: &'static str) -> Result<(), Error> {
        use Constraint::*;

        let mut todo = vec![first];
        let mut undo = Vec::new();

        let (root, new) = loop {
            let Some(task) = todo.pop() else {
                return Ok(());
            };

            let binding = match task {
                Unify(x, y) => self.unify_pair(x, y, &mut undo),
                Bind(i, bound) => Some((self.find(i), bound)),
                Finish(i, complete) => {
                    let root = self.find(i);
                    let bound = &self.slab[root].bound;
                    if matches!(bound, Bound::Sum(..) | Bound::Product(..))
                        && let Some(ty) = complete.or_else(|| self.complete_pair(bound))
                    {
                        self.replace_bound(root, Bound::Complete(ty), &mut undo);
                    }
                    continue;
                }
            };

            let Some((root, new)) = binding else { continue };
            let cur = &self.slab[root].bound;
            match (cur, &new) {
                (_, Bound::Free(_)) => continue,
                (Bound::Free(_), _) => self.replace_bound(root, new, &mut undo),
                (Bound::Complete(a), Bound::Complete(b)) if a == b => continue,
                (Bound::Sum(a, b), Bound::Sum(c, d))
                | (Bound::Product(a, b), Bound::Product(c, d)) => {
                    todo.extend([Finish(root, None), Unify(*b, *d), Unify(*a, *c)]);
                }
                (Bound::Complete(ty), inc) | (inc, Bound::Complete(ty)) => {
                    let ((CompleteBound::Product(l, r), Bound::Product(a, b))
                    | (CompleteBound::Sum(l, r), Bound::Sum(a, b))) = (ty.bound(), inc)
                    else {
                        break (root, new);
                    };
                    if !matches!(cur, Bound::Complete(_)) {
                        todo.push(Finish(root, Some(Arc::clone(ty))));
                    }
                    todo.push(Bind(*b, Bound::Complete(Arc::clone(r))));
                    todo.push(Bind(*a, Bound::Complete(Arc::clone(l))));
                }
                _ => break (root, new),
            }
        };

        // Capture both conflicting bounds while the temporary links are still visible.
        let tmp = self.alloc_bound(new);
        let error = Error::Bind {
            existing_bound: self.incomplete(root),
            new_bound: self.incomplete(tmp),
            hint,
        };
        self.slab.pop();
        self.rollback(undo);
        Err(error)
    }

    fn fold_dag<T: Clone>(
        &self,
        start: usize,
        mut f: impl FnMut(usize, &Bound, Option<(T, T)>) -> T,
    ) -> Option<T> {
        let root = self.find(start);
        let mut out: HashMap<usize, Option<T>> = HashMap::new();
        let mut stack = vec![(root, false)];

        while let Some((idx, ready)) = stack.pop() {
            if ready {
                let kids = self
                    .children(idx)
                    .map(|(l, r)| (out[&l].clone().unwrap(), out[&r].clone().unwrap()));
                let val = f(idx, &self.slab[idx].bound, kids);
                out.insert(idx, Some(val));
                continue;
            }

            // An unfinished entry is an ancestor on this path, so revisiting it signals a cycle.
            match out.entry(idx) {
                Occupied(entry) if entry.get().is_none() => return None,
                Occupied(_) => continue,
                Vacant(entry) => {
                    entry.insert(None);
                }
            }

            stack.push((idx, true));
            if let Some((l, r)) = self.children(idx) {
                stack.extend([(r, false), (l, false)]);
            }
        }

        out.remove(&root).flatten()
    }

    fn incomplete(&self, start: usize) -> Arc<Incomplete> {
        self.fold_dag(start, |_, b, kids| {
            Arc::new(match (b, kids) {
                (Bound::Free(s), _) => Incomplete::Free(s.clone()),
                (Bound::Complete(a), _) => Incomplete::Final(Arc::clone(a)),
                (Bound::Sum(..), Some((l, r))) => Incomplete::Sum(l, r),
                (Bound::Product(..), Some((l, r))) => Incomplete::Product(l, r),
                _ => unreachable!(),
            })
        })
        .unwrap_or_else(|| Arc::new(Incomplete::Cycle))
    }

    fn finalize(&mut self, start: usize) -> Result<Arc<Final>, Error> {
        let root = self.find(start);
        if let Bound::Complete(a) = &self.slab[root].bound {
            return Ok(Arc::clone(a));
        }

        let mut updates = Vec::new();
        let fin = self
            .fold_dag(root, |idx, b, kids| {
                let fin = match (b, kids) {
                    (Bound::Free(_), _) => Final::unit(),
                    (Bound::Complete(a), _) => return Arc::clone(a),
                    (Bound::Sum(..), Some((l, r))) => Final::sum(l, r),
                    (Bound::Product(..), Some((l, r))) => Final::product(l, r),
                    _ => unreachable!(),
                };
                updates.push((idx, Arc::clone(&fin)));
                fin
            })
            .ok_or_else(|| Error::OccursCheck {
                infinite_bound: Arc::new(Incomplete::Cycle),
            })?;

        for (idx, fin) in updates {
            assert!(
                !matches!(self.slab[idx].bound, Bound::Complete(..)),
                "tried to modify finalized type"
            );
            self.slab[idx].bound = Bound::Complete(fin);
        }

        Ok(fin)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn deep_unification() {
        Context::with_context(|ctx| {
            let mut a = Type::free(&ctx, "a".into());
            let mut b = Type::free(&ctx, "b".into());
            let mut complete = Final::u1();
            for _ in 0..20_000 {
                a = Type::product(&ctx, a, Type::unit(&ctx));
                b = Type::product(&ctx, b, Type::unit(&ctx));
                complete = Final::product(complete, Final::unit());
            }

            ctx.unify(&a, &b, "pair").unwrap();
            ctx.unify(&b, &Type::complete(&ctx, complete.clone()), "bind")
                .unwrap();

            assert_eq!(a.tmr(), Some(complete.tmr()));
        });
    }

    #[test]
    fn failed_unification_restores_all_constraints() {
        Context::with_context(|ctx| {
            let a = Type::free(&ctx, "a".into());
            let b = Type::free(&ctx, "b".into());
            let c = Type::free(&ctx, "c".into());
            ctx.unify(&a, &Type::free(&ctx, "d".into()), "rank")
                .unwrap();
            ctx.unify(&b, &c, "alias").unwrap();

            // Visiting `c` follows the temporary link from `b` to `a` before the last pair fails.
            let left = Type::product(
                &ctx,
                a.clone(),
                Type::product(&ctx, a.clone(), Type::unit(&ctx)),
            );
            let right = Type::product(
                &ctx,
                b.clone(),
                Type::product(&ctx, c.clone(), Type::two_two_n(&ctx, 0)),
            );
            let snapshot = || {
                ctx.lock()
                    .slab
                    .iter()
                    .map(|e| (e.parent, e.rank))
                    .collect::<Vec<_>>()
            };
            let before = snapshot();

            assert!(ctx.unify(&left, &right, "mismatch").is_err());
            assert_eq!(snapshot(), before);

            let complete = Type::complete(&ctx, Final::product(Final::u1(), Final::u1()));
            let error = ctx.unify(&left, &complete, "late mismatch").unwrap_err();
            assert_eq!(
                error.to_string(),
                "failed to apply bound `2` to existing bound `2 × 1`: late mismatch"
            );
            assert!(!a.is_final());

            ctx.unify(&a, &Type::unit(&ctx), "retry").unwrap();
            assert!(!b.is_final() && !c.is_final());
        });
    }

    #[test]
    fn complete_binding_preserves_finality() {
        Context::with_context(|ctx| {
            let free = || Type::free(&ctx, "a".into());
            for (pair, ty) in [
                (
                    Type::sum(&ctx, free(), Type::unit(&ctx)),
                    Final::sum(Final::u1(), Final::unit()),
                ),
                (
                    Type::product(&ctx, free(), Type::unit(&ctx)),
                    Final::product(Final::u1(), Final::unit()),
                ),
            ] {
                let full = Type::complete(&ctx, ty.clone());

                ctx.unify(&pair, &full, "complete").unwrap();

                for t in [pair, full] {
                    assert!(t.is_final());
                    assert_eq!(t.tmr(), Some(ty.tmr()));
                    assert_eq!(t.final_data().as_ref(), Some(&ty));
                }
            }
        });
    }
}
