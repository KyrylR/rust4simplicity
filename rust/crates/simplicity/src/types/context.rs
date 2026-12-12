// SPDX-License-Identifier: MIT OR Apache-2.0

//! Type Inference Context with flat slab union-find.

use std::any::TypeId;
use std::collections::HashMap;
use std::marker::PhantomData;
use std::sync::{Arc, Mutex, MutexGuard};
use std::{fmt, mem};

use ghost_cell::GhostToken;

use crate::dag::{Dag, DagLike};
use crate::jet::Jet;

use super::{Bound, CompleteBound, Error, Final, Incomplete, Type};

type InvariantLifetime<'brand> = PhantomData<fn(&'brand ()) -> &'brand ()>;

/// Type inference context, or handle to a context.
#[derive(Clone)]
pub struct Context<'brand> {
    inner: Arc<Mutex<ContextInner<'brand>>>,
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

impl<'brand> Context<'brand> {
    /// Creates a scope with a new empty type inference context.
    pub fn with_context<R, F: for<'new_brand> FnOnce(Context<'new_brand>) -> R>(fun: F) -> R {
        GhostToken::new(|token| fun(Context::new(token)))
    }

    /// Creates a new empty type inference context.
    pub fn new(token: GhostToken<'brand>) -> Self {
        Context {
            inner: Arc::new(Mutex::new(ContextInner {
                _token: token,
                slab: vec![],
                jet_type: None,
            })),
        }
    }

    fn alloc(&self, bound: Bound) -> BoundRef<'brand> {
        BoundRef::new(self.lock().alloc_bound(bound))
    }

    /// Allocate a new free type bound, and return a reference to it.
    pub fn alloc_free(&self, name: String) -> BoundRef<'brand> {
        self.alloc(Bound::Free(name))
    }

    /// Allocate a new unit type bound, and return a reference to it.
    pub fn alloc_unit(&self) -> BoundRef<'brand> {
        self.alloc(Bound::Complete(Final::unit()))
    }

    /// Allocate a new complete type bound, and return a reference to it.
    pub fn alloc_complete(&self, data: Arc<Final>) -> BoundRef<'brand> {
        self.alloc(Bound::Complete(data))
    }

    fn alloc_pair(&self, l: Type<'brand>, r: Type<'brand>, sum: bool) -> BoundRef<'brand> {
        let mut lock = self.lock();
        let bound = match lock.complete_pair(l.index, r.index) {
            Some((a, b)) => Bound::Complete(if sum {
                Final::sum(a, b)
            } else {
                Final::product(a, b)
            }),
            None if sum => Bound::Sum(l.index, r.index),
            None => Bound::Product(l.index, r.index),
        };
        BoundRef::new(lock.alloc_bound(bound))
    }

    /// Allocate a new sum-type bound, and return a reference to it.
    pub fn alloc_sum(&self, left: Type<'brand>, right: Type<'brand>) -> BoundRef<'brand> {
        self.alloc_pair(left, right, true)
    }

    /// Allocate a new product-type bound, and return a reference to it.
    pub fn alloc_product(&self, left: Type<'brand>, right: Type<'brand>) -> BoundRef<'brand> {
        self.alloc_pair(left, right, false)
    }

    /// Creates a new handle to the context.
    pub fn shallow_clone(&self) -> Self {
        self.clone()
    }

    /// Checks whether two inference contexts are equal, and returns an error if not.
    pub fn check_eq(&self, other: &Self) -> Result<(), Error> {
        (self == other)
            .then_some(())
            .ok_or(Error::InferenceContextMismatch)
    }

    /// Asserts that all jets in this context have the same concrete type.
    pub fn check_jet(&self, jet: &dyn Jet) {
        let new_id = jet.as_any().type_id();
        let mut lock = self.lock();
        if let Some(id) = lock.jet_type {
            assert!(id == new_id, "mixed jet types in context");
        } else {
            lock.jet_type = Some(new_id);
        }
    }

    /// Binds the type to a product bound formed by the two inner types.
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

    /// Unify the type with another one.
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
        let lock = self.lock();
        let root = lock.find(idx);
        lock.slab[root].bound.clone()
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

    fn lock(&self) -> MutexGuard<'_, ContextInner<'brand>> {
        self.inner.lock().unwrap()
    }
}

/// Handle to an allocated type bound inside a [`Context`].
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct BoundRef<'brand> {
    phantom: InvariantLifetime<'brand>,
    pub(super) index: usize,
}

impl<'brand> BoundRef<'brand> {
    fn new(index: usize) -> Self {
        Self {
            phantom: PhantomData,
            index,
        }
    }

    /// Creates an occurs-check identifier for this bound.
    pub fn occurs_check_id(&self) -> OccursCheckId<'brand> {
        OccursCheckId {
            phantom: PhantomData,
            index: self.index,
        }
    }
}

impl<'brand> DagLike for (&'_ Context<'brand>, BoundRef<'brand>) {
    type Node = BoundRef<'brand>;
    fn data(&self) -> &BoundRef<'brand> {
        &self.1
    }
    fn as_dag_node(&self) -> Dag<Self> {
        let lock = self.0.lock();
        let root = lock.find(self.1.index);
        match lock.children(root) {
            None => Dag::Nullary,
            Some((l, r)) => Dag::Binary((self.0, BoundRef::new(l)), (self.0, BoundRef::new(r))),
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
pub struct OccursCheckId<'brand> {
    phantom: InvariantLifetime<'brand>,
    index: usize,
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

    // Union by rank bounds the height. Read-only lookup keeps every parent
    // change within the undo log, even while constructing an error.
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

    fn reassign_non_complete(&mut self, root: usize, new: Bound) {
        assert!(
            !matches!(self.slab[root].bound, Bound::Complete(..)),
            "tried to modify finalized type"
        );
        self.slab[root].bound = new;
    }

    fn complete_pair(&self, a: usize, b: usize) -> Option<(Arc<Final>, Arc<Final>)> {
        let (ra, rb) = (self.find(a), self.find(b));
        match (&self.slab[ra].bound, &self.slab[rb].bound) {
            (Bound::Complete(d1), Bound::Complete(d2)) => Some((Arc::clone(d1), Arc::clone(d2))),
            _ => None,
        }
    }

    fn solve(&mut self, first: Constraint, hint: &'static str) -> Result<(), Error> {
        use Constraint::*;
        let mut todo = vec![first];
        let mut undo = Vec::new();
        while let Some(task) = todo.pop() {
            let (root, new) = match task {
                Unify(x, y) => {
                    let (mut a, mut b) = (self.find(x), self.find(y));
                    if a == b {
                        continue;
                    }
                    if self.slab[a].rank < self.slab[b].rank {
                        mem::swap(&mut a, &mut b);
                    }
                    let bumped = self.slab[a].rank == self.slab[b].rank;
                    undo.push(Undo::Link { child: b, bumped });
                    self.slab[a].rank += usize::from(bumped);
                    self.slab[b].parent = a;
                    (a, self.slab[b].bound.clone())
                }
                Bind(i, bound) => (self.find(i), bound),
                Finish(i, complete) => {
                    let root = self.find(i);
                    let Some((l, r)) = self.children(root) else {
                        continue;
                    };
                    let ty = if let Some(ty) = complete {
                        ty
                    } else {
                        let Some((a, b)) = self.complete_pair(l, r) else {
                            continue;
                        };
                        if matches!(self.slab[root].bound, Bound::Sum(..)) {
                            Final::sum(a, b)
                        } else {
                            Final::product(a, b)
                        }
                    };
                    let old = mem::replace(&mut self.slab[root].bound, Bound::Complete(ty));
                    undo.push(Undo::Bound(root, old));
                    continue;
                }
            };
            let cur = &self.slab[root].bound;
            match (cur, &new) {
                (_, Bound::Free(_)) => continue,
                (Bound::Free(_), _) => {
                    let old = mem::replace(&mut self.slab[root].bound, new);
                    undo.push(Undo::Bound(root, old));
                    continue;
                }
                (Bound::Complete(a), Bound::Complete(b)) if a == b => continue,
                (Bound::Sum(a, b), Bound::Sum(c, d))
                | (Bound::Product(a, b), Bound::Product(c, d)) => {
                    todo.extend([Finish(root, None), Unify(*b, *d), Unify(*a, *c)]);
                    continue;
                }
                (Bound::Complete(ty), inc) | (inc, Bound::Complete(ty)) => {
                    if let (CompleteBound::Product(l, r), Bound::Product(a, b))
                    | (CompleteBound::Sum(l, r), Bound::Sum(a, b)) = (ty.bound(), inc)
                    {
                        if !matches!(cur, Bound::Complete(_)) {
                            todo.push(Finish(root, Some(Arc::clone(ty))));
                        }
                        todo.push(Bind(*b, Bound::Complete(Arc::clone(r))));
                        todo.push(Bind(*a, Bound::Complete(Arc::clone(l))));
                        continue;
                    }
                }
                _ => {}
            }
            let tmp = self.alloc_bound(new);
            let error = Error::Bind {
                existing_bound: self.incomplete(root),
                new_bound: self.incomplete(tmp),
                hint,
            };
            self.slab.pop();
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
            return Err(error);
        }
        Ok(())
    }

    fn fold_dag<T: Clone>(
        &mut self,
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
            } else {
                match out.get(&idx) {
                    Some(Some(_)) => continue,
                    Some(None) => return None,
                    None => {
                        out.insert(idx, None);
                        stack.push((idx, true));
                        if let Some((l, r)) = self.children(idx) {
                            stack.push((r, false));
                            stack.push((l, false));
                        }
                    }
                }
            }
        }
        out.remove(&root).flatten()
    }

    fn incomplete(&mut self, start: usize) -> Arc<Incomplete> {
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
            self.reassign_non_complete(idx, Bound::Complete(fin));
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
            // After b links to a, visiting c walks through that temporary link
            // before the last pair of children fails.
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
            assert!(ctx.unify(&left, &complete, "late mismatch").is_err());
            assert!(!a.is_final());
            ctx.unify(&a, &Type::unit(&ctx), "retry").unwrap();
            assert!(!b.is_final() && !c.is_final());
        });
    }

    #[test]
    fn complete_binding_preserves_finality() {
        Context::with_context(|ctx| {
            for sum in [false, true] {
                let a = Type::free(&ctx, "a".into());
                let b = Type::unit(&ctx);
                let (pair, ty) = if sum {
                    (
                        Type::sum(&ctx, a, b),
                        Final::sum(Final::u1(), Final::unit()),
                    )
                } else {
                    (
                        Type::product(&ctx, a, b),
                        Final::product(Final::u1(), Final::unit()),
                    )
                };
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
