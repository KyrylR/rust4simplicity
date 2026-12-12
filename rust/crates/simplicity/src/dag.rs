// SPDX-License-Identifier: MIT OR Apache-2.0

//! General DAG iteration utilities

use std::collections::{HashMap, hash_map::Entry};
use std::fmt;
use std::hash::Hash;
use std::sync::Arc;

use crate::node::{self, Node};

/// Abstract node of a directed acyclic graph, tracking out-degree.
#[derive(Clone, Debug)]
pub enum Dag<T> {
    /// Combinator with no children
    Nullary,
    /// Combinator with one child
    Unary(T),
    /// Combinator with two children
    Binary(T, T),
}

impl<T> Dag<T> {
    /// Given a DAG of one type, convert it to a DAG of another type.
    pub fn map<U, F: FnMut(T) -> U>(self, mut f: F) -> Dag<U> {
        match self {
            Dag::Nullary => Dag::Nullary,
            Dag::Unary(t) => Dag::Unary(f(t)),
            Dag::Binary(l, r) => Dag::Binary(f(l), f(r)),
        }
    }
}

pub(crate) fn record_id<K: Hash + Eq>(
    map: &mut HashMap<K, usize>,
    key: K,
    index: usize,
) -> Option<usize> {
    match map.entry(key) {
        Entry::Occupied(occ) => Some(*occ.get()),
        Entry::Vacant(vac) => {
            vac.insert(index);
            None
        }
    }
}

/// How much sharing/expansion to do when running an iterator over a DAG.
pub trait SharingTracker<D: DagLike> {
    /// Record `object` at `index` if unseen, or return the previously recorded index.
    fn record(&mut self, object: &D, index: usize) -> Option<usize>;

    /// Check whether `object` has been seen before and return its recorded index.
    fn seen_before(&self, object: &D) -> Option<usize>;
}

impl<D: DagLike> SharingTracker<D> for &mut dyn SharingTracker<D> {
    fn record(&mut self, object: &D, index: usize) -> Option<usize> {
        (**self).record(object, index)
    }
    fn seen_before(&self, object: &D) -> Option<usize> {
        (**self).seen_before(object)
    }
}

/// Do not share at all; yield every node in the expanded DAG.
#[derive(Clone, Debug, Default)]
pub struct NoSharing;

impl<D: DagLike> SharingTracker<D> for NoSharing {
    fn record(&mut self, _: &D, _: usize) -> Option<usize> {
        None
    }
    fn seen_before(&self, _: &D) -> Option<usize> {
        None
    }
}

/// Share using pointer identity.
#[derive(Clone, Debug, Default)]
pub struct InternalSharing {
    map: HashMap<PointerId, usize>,
}

impl<D: DagLike> SharingTracker<D> for InternalSharing {
    fn record(&mut self, d: &D, index: usize) -> Option<usize> {
        record_id(&mut self.map, PointerId::from(d), index)
    }
    fn seen_before(&self, d: &D) -> Option<usize> {
        self.map.get(&PointerId::from(d)).copied()
    }
}

/// Maximal sharing: share every node whose CMR and cached data match.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MaxSharing<N: node::Marker> {
    map: HashMap<N::SharingId, usize>,
}

impl<N: node::Marker> Default for MaxSharing<N> {
    fn default() -> Self {
        Self {
            map: HashMap::default(),
        }
    }
}

impl<N: node::Marker> SharingTracker<&Node<N>> for MaxSharing<N> {
    fn record(&mut self, d: &&Node<N>, index: usize) -> Option<usize> {
        record_id(&mut self.map, d.sharing_id()?, index)
    }
    fn seen_before(&self, d: &&Node<N>) -> Option<usize> {
        self.map.get(&d.sharing_id()?).copied()
    }
}

impl<N: node::Marker> SharingTracker<Arc<Node<N>>> for MaxSharing<N> {
    fn record(&mut self, d: &Arc<Node<N>>, index: usize) -> Option<usize> {
        self.record(&d.as_ref(), index)
    }
    fn seen_before(&self, d: &Arc<Node<N>>) -> Option<usize> {
        self.seen_before(&d.as_ref())
    }
}

impl<N, D> SharingTracker<SwapChildren<D>> for MaxSharing<N>
where
    D: DagLike,
    MaxSharing<N>: SharingTracker<D>,
    N: node::Marker,
{
    fn record(&mut self, d: &SwapChildren<D>, index: usize) -> Option<usize> {
        self.record(&d.0, index)
    }
    fn seen_before(&self, d: &SwapChildren<D>) -> Option<usize> {
        self.seen_before(&d.0)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq, Hash)]
struct PointerId(usize);

impl<D: DagLike> From<&D> for PointerId {
    fn from(dag: &D) -> Self {
        PointerId(dag.data() as *const _ as usize)
    }
}

/// Return type of the [`DagLike::rtl_post_order_iter`] method.
pub type RtlPostOrderIter<D, S> = std::iter::Map<
    PostOrderIter<SwapChildren<D>, S>,
    fn(PostOrderIterItem<SwapChildren<D>>) -> PostOrderIterItem<D>,
>;

/// A trait for any reference-like type having the shape of a Simplicity DAG.
pub trait DagLike: Sized {
    /// The type of the DAG node, with no references or wrappers.
    type Node;

    /// A pointer to the underlying data.
    fn data(&self) -> &Self::Node;

    /// Interpret the node as a DAG node.
    fn as_dag_node(&self) -> Dag<Self>;

    /// Accessor for the left child of the node, if one exists.
    fn left_child(&self) -> Option<Self> {
        match self.as_dag_node() {
            Dag::Nullary => None,
            Dag::Unary(sub) | Dag::Binary(sub, _) => Some(sub),
        }
    }

    /// Accessor for the right child of the node, if one exists.
    fn right_child(&self) -> Option<Self> {
        match self.as_dag_node() {
            Dag::Binary(_, right) => Some(right),
            Dag::Nullary | Dag::Unary(_) => None,
        }
    }

    /// Number of children that the node has.
    fn n_children(&self) -> usize {
        match self.as_dag_node() {
            Dag::Nullary => 0,
            Dag::Unary(..) => 1,
            Dag::Binary(..) => 2,
        }
    }

    /// Obtains an iterator of all the nodes rooted at the DAG, in right-to-left post order.
    fn rtl_post_order_iter<S: SharingTracker<SwapChildren<Self>> + Default>(
        self,
    ) -> RtlPostOrderIter<Self, S> {
        SwapChildren(self)
            .post_order_iter_with_tracker(S::default())
            .map(PostOrderIterItem::unswap)
    }

    /// Obtains an iterator of all the nodes rooted at the DAG, in pre-order.
    fn pre_order_iter<S: SharingTracker<Self> + Default>(self) -> PreOrderIter<Self, S> {
        PreOrderIter {
            stack: vec![self],
            tracker: S::default(),
        }
    }

    /// Obtains a verbose iterator of all the nodes rooted at the DAG, in pre-order.
    fn verbose_pre_order_iter<S: SharingTracker<Self> + Default>(
        self,
        max_depth: Option<usize>,
    ) -> VerbosePreOrderIter<Self, S>
    where
        Self: Clone,
    {
        VerbosePreOrderIter {
            stack: vec![PreOrderIterItem::initial(self, 0, None)],
            index: 0,
            max_depth,
            tracker: S::default(),
        }
    }

    /// Obtains an iterator of all the nodes rooted at the DAG, in post order.
    fn post_order_iter<S: SharingTracker<Self> + Default>(self) -> PostOrderIter<Self, S> {
        self.post_order_iter_with_tracker(S::default())
    }

    /// Checks whether a DAG's internal sharing matches the given target sharing.
    #[allow(clippy::wrong_self_convention)]
    fn is_shared_as<S: SharingTracker<Self> + Default>(self) -> bool
    where
        Self: Clone,
    {
        self.clone()
            .post_order_iter::<InternalSharing>()
            .zip(self.post_order_iter::<S>())
            .all(|(a, b)| PointerId::from(&a.node) == PointerId::from(&b.node))
    }

    /// Obtains a post-order iterator of all the nodes rooted at the DAG using `tracker`.
    fn post_order_iter_with_tracker<S: SharingTracker<Self>>(
        self,
        tracker: S,
    ) -> PostOrderIter<Self, S> {
        PostOrderIter {
            index: 0,
            stack: vec![IterStackItem::unprocessed(self, None)],
            tracker,
        }
    }
}

/// Wrapper around a DAG-like reference that swaps binary children.
///
/// Implicitly used by [`DagLike::rtl_post_order_iter`]; call
/// [`PostOrderIterItem::unswap`] to restore child indices.
#[derive(Clone, Debug)]
pub struct SwapChildren<D>(D);

impl<D: DagLike> DagLike for SwapChildren<D> {
    type Node = D::Node;

    fn data(&self) -> &Self::Node {
        self.0.data()
    }

    fn as_dag_node(&self) -> Dag<Self> {
        match self.0.as_dag_node() {
            Dag::Nullary => Dag::Nullary,
            Dag::Unary(sub) => Dag::Unary(SwapChildren(sub)),
            Dag::Binary(left, right) => Dag::Binary(SwapChildren(right), SwapChildren(left)),
        }
    }
}

impl<N: node::Marker> DagLike for &'_ Node<N> {
    type Node = Node<N>;

    fn data(&self) -> &Node<N> {
        self
    }

    fn as_dag_node(&self) -> Dag<Self> {
        self.inner().as_dag()
    }
}

impl<N: node::Marker> DagLike for Arc<Node<N>> {
    type Node = Node<N>;

    fn data(&self) -> &Node<N> {
        self
    }

    fn as_dag_node(&self) -> Dag<Self> {
        self.inner().as_dag_arc()
    }
}

#[derive(Clone, Debug)]
struct IterStackItem<D> {
    elem: D,
    processed: bool,
    left_idx: Option<usize>,
    right_idx: Option<usize>,
    parent: Option<(usize, bool)>,
}

impl<D: DagLike> IterStackItem<D> {
    fn unprocessed(elem: D, parent: Option<(usize, bool)>) -> Self {
        Self {
            elem,
            processed: false,
            left_idx: None,
            right_idx: None,
            parent,
        }
    }
}

/// Iterates over a DAG in _post order_ (left child, right child, parent).
#[derive(Clone, Debug)]
pub struct PostOrderIter<D, S> {
    index: usize,
    stack: Vec<IterStackItem<D>>,
    tracker: S,
}

/// A set of data yielded by a [`PostOrderIter`].
#[derive(Clone, Debug)]
pub struct PostOrderIterItem<D> {
    /// The actual node data
    pub node: D,
    /// The index of this node
    pub index: usize,
    /// The index of this node's left child, if it has one
    pub left_index: Option<usize>,
    /// The index of this node's right child, if it has one
    pub right_index: Option<usize>,
}

impl<D: DagLike> PostOrderIterItem<SwapChildren<D>> {
    /// Correct child indices after iterating with [`SwapChildren`].
    pub fn unswap(mut self) -> PostOrderIterItem<D> {
        if matches!(self.node.as_dag_node(), Dag::Binary(..)) {
            std::mem::swap(&mut self.left_index, &mut self.right_index);
        }
        PostOrderIterItem {
            node: self.node.0,
            index: self.index,
            left_index: self.left_index,
            right_index: self.right_index,
        }
    }
}

impl<D: DagLike, S: SharingTracker<D>> Iterator for PostOrderIter<D, S> {
    type Item = PostOrderIterItem<D>;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let mut current = self.stack.pop()?;
            if !current.processed {
                current.processed = true;
                let resolve =
                    |child: D, slot: &mut Option<usize>| match self.tracker.seen_before(&child) {
                        Some(idx) => {
                            *slot = Some(idx);
                            None
                        }
                        None => Some(child),
                    };
                let (left, right) = match current.elem.as_dag_node() {
                    Dag::Nullary => (None, None),
                    Dag::Unary(l) => (resolve(l, &mut current.left_idx), None),
                    Dag::Binary(l, r) => (
                        resolve(l, &mut current.left_idx),
                        resolve(r, &mut current.right_idx),
                    ),
                };
                let parent_idx = self.stack.len();
                self.stack.push(current);
                if let Some(r) = right {
                    self.stack
                        .push(IterStackItem::unprocessed(r, Some((parent_idx, true))));
                }
                if let Some(l) = left {
                    self.stack
                        .push(IterStackItem::unprocessed(l, Some((parent_idx, false))));
                }
            } else {
                let seen = self.tracker.record(&current.elem, self.index);
                let current_index = seen.unwrap_or(self.index);
                match current.parent {
                    None => assert_eq!(self.stack.len(), 0),
                    Some((idx, is_right)) => {
                        let parent = &mut self.stack[idx];
                        assert!(parent.processed);
                        if is_right {
                            parent.right_idx = Some(current_index);
                        } else {
                            parent.left_idx = Some(current_index);
                        }
                    }
                }
                if seen.is_some() {
                    continue;
                }
                self.index += 1;
                return Some(PostOrderIterItem {
                    node: current.elem,
                    index: current_index,
                    left_index: current.left_idx,
                    right_index: current.right_idx,
                });
            }
        }
    }
}

impl<'a, N: node::Marker, S: SharingTracker<&'a Node<N>> + Clone> PostOrderIter<&'a Node<N>, S> {
    /// Adapt the iterator to only yield witnesses.
    pub fn into_witnesses(self) -> impl Iterator<Item = &'a N::Witness> + Clone {
        self.filter_map(|data| match data.node.inner() {
            node::Inner::Witness(value) => Some(value),
            _ => None,
        })
    }
}

impl<D: DagLike, S: SharingTracker<D>> PostOrderIter<D, S> {
    /// Display the DAG as an indexed list in post order.
    pub fn into_display<F, G>(
        self,
        f: &mut fmt::Formatter<'_>,
        mut display_body: F,
        mut display_aux: G,
    ) -> fmt::Result
    where
        F: FnMut(&D, &mut fmt::Formatter<'_>) -> fmt::Result,
        G: FnMut(&D, &mut fmt::Formatter<'_>) -> fmt::Result,
    {
        for data in self {
            write!(f, "{}: ", data.index)?;
            display_body(&data.node, f)?;
            match (data.left_index, data.right_index) {
                (Some(i), Some(j)) => write!(f, "({i}, {j})")?,
                (Some(i), None) => write!(f, "({i})")?,
                _ => {}
            }
            display_aux(&data.node, f)?;
            f.write_str("\n")?;
        }
        Ok(())
    }
}

/// Iterates over a DAG in _pre order_.
#[derive(Clone, Debug)]
pub struct PreOrderIter<D, S> {
    stack: Vec<D>,
    tracker: S,
}

impl<D: DagLike, S: SharingTracker<D>> Iterator for PreOrderIter<D, S> {
    type Item = D;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(top) = self.stack.pop() {
            if self.tracker.record(&top, 0).is_none() {
                match top.as_dag_node() {
                    Dag::Nullary => {}
                    Dag::Unary(c) => self.stack.push(c),
                    Dag::Binary(l, r) => self.stack.extend([r, l]),
                }
                return Some(top);
            }
        }
        None
    }
}

/// Iterates over a DAG in "verbose pre order", yielding each node before and after each child.
///
/// Distinguish visits via [`PreOrderIterItem::n_children_yielded`] and
/// [`PreOrderIterItem::is_complete`].
#[derive(Clone, Debug)]
pub struct VerbosePreOrderIter<D, S> {
    stack: Vec<PreOrderIterItem<D>>,
    max_depth: Option<usize>,
    index: usize,
    tracker: S,
}

impl<D: DagLike + Clone, S: SharingTracker<D>> Iterator for VerbosePreOrderIter<D, S> {
    type Item = PreOrderIterItem<D>;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(mut top) = self.stack.pop() {
            if top.n_children_yielded == 0 {
                if self.tracker.record(&top.node, 0).is_some() {
                    continue;
                }
                top.index = self.index;
                self.index += 1;
            }
            let n = top.node.n_children();
            if top.n_children_yielded < n {
                self.stack.push(PreOrderIterItem {
                    n_children_yielded: top.n_children_yielded + 1,
                    is_complete: top.n_children_yielded + 1 == n,
                    ..top.clone()
                });
                if self.max_depth.is_none_or(|max| top.depth < max) {
                    let child = if top.n_children_yielded == 0 {
                        top.node.left_child()
                    } else {
                        top.node.right_child()
                    }
                    .unwrap();
                    self.stack.push(PreOrderIterItem::initial(
                        child,
                        top.depth + 1,
                        Some(top.node.clone()),
                    ));
                }
            }
            return Some(top);
        }
        None
    }
}

/// A set of data yielded by a [`VerbosePreOrderIter`].
#[derive(Clone, Debug)]
pub struct PreOrderIterItem<D> {
    /// The actual element being yielded.
    pub node: D,
    /// The parent of this node (`None` for the initial node).
    pub parent: Option<D>,
    /// The index when the element was first yielded.
    pub index: usize,
    /// The distance of this element from the initial node (0 for root).
    pub depth: usize,
    /// How many of this item's children have been yielded.
    pub n_children_yielded: usize,
    /// Whether this item is done (will not be yielded again).
    pub is_complete: bool,
}

impl<D: DagLike + Clone> PreOrderIterItem<D> {
    fn initial(node: D, depth: usize, parent: Option<D>) -> Self {
        Self {
            is_complete: matches!(node.as_dag_node(), Dag::Nullary),
            node,
            parent,
            index: 0,
            depth,
            n_children_yielded: 0,
        }
    }
}
