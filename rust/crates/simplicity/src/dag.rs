// SPDX-License-Identifier: MIT OR Apache-2.0

//! Traverse directed acyclic graphs with configurable node sharing.

use std::collections::{HashMap, hash_map::Entry};
use std::fmt;
use std::hash::Hash;
use std::sync::Arc;

use crate::node::{self, Node};

/// The children of a node in a directed acyclic graph.
#[derive(Clone, Debug)]
pub enum Dag<T> {
    /// A node with no children.
    Nullary,
    /// A node with one child.
    Unary(T),
    /// A node with two children.
    Binary(T, T),
}

impl<T> Dag<T> {
    /// Apply a function to each child, from left to right.
    pub fn map<U, F: FnMut(T) -> U>(self, mut f: F) -> Dag<U> {
        match self {
            Dag::Nullary => Dag::Nullary,
            Dag::Unary(t) => Dag::Unary(f(t)),
            Dag::Binary(l, r) => Dag::Binary(f(l), f(r)),
        }
    }
}

/// Detach uniquely owned descendants iteratively to avoid recursive drops.
pub(crate) fn drain_arc<T>(node: &mut T, mut detach: impl FnMut(&mut T) -> Dag<Arc<T>>) {
    let mut stack = Vec::new();
    detach(node).map(|c| stack.push(c));
    while let Some(child) = stack.pop() {
        if let Some(mut owned) = Arc::into_inner(child) {
            detach(&mut owned).map(|c| stack.push(c));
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

/// Decide which nodes a traversal can reuse.
pub trait SharingTracker<D: DagLike> {
    /// Record `object` at `index` if unseen, or return the previously recorded index.
    fn record(&mut self, object: &D, index: usize) -> Option<usize>;

    /// Check whether `object` has been seen before and return its recorded index.
    fn seen_before(&self, object: &D) -> Option<usize>;
}

macro_rules! fwd_tracker {
    ([$($g:tt)*] $d:ty, $t:ty $(where [$($w:tt)*])? => |$s:ident, $x:ident| $target:expr, $arg:expr) => {
        impl<$($g)*> SharingTracker<$d> for $t $(where $($w)*)? {
            fn record(&mut $s, $x: &$d, i: usize) -> Option<usize> { $target.record($arg, i) }
            fn seen_before(&$s, $x: &$d) -> Option<usize> { $target.seen_before($arg) }
        }
    };
}

fwd_tracker!([D: DagLike] D, &mut dyn SharingTracker<D> => |self, d| (**self), d);

/// Yield every occurrence of a node in the expanded DAG.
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

/// Reuse every node with the same sharing ID.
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

fwd_tracker!([N: node::Marker] Arc<Node<N>>, MaxSharing<N> => |self, d| self, &d.as_ref());
fwd_tracker!(
    [N: node::Marker, D: DagLike] SwapChildren<D>, MaxSharing<N>
    where [MaxSharing<N>: SharingTracker<D>]
    => |self, d| self, &d.0
);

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

/// A reference to a node with at most two ordered children.
pub trait DagLike: Sized {
    /// The type of the DAG node, with no references or wrappers.
    type Node;
    /// A pointer to the underlying data.
    fn data(&self) -> &Self::Node;
    /// Interpret the node as a DAG node.
    fn as_dag_node(&self) -> Dag<Self>;

    /// Return the only child of a unary node or the left child of a binary node.
    fn left_child(&self) -> Option<Self> {
        match self.as_dag_node() {
            Dag::Nullary => None,
            Dag::Unary(sub) | Dag::Binary(sub, _) => Some(sub),
        }
    }

    /// Return the right child of a binary node.
    fn right_child(&self) -> Option<Self> {
        match self.as_dag_node() {
            Dag::Binary(_, right) => Some(right),
            _ => None,
        }
    }

    /// Count the node's children.
    fn n_children(&self) -> usize {
        match self.as_dag_node() {
            Dag::Nullary => 0,
            Dag::Unary(..) => 1,
            Dag::Binary(..) => 2,
        }
    }

    /// Visit children from right to left before their parent.
    fn rtl_post_order_iter<S: SharingTracker<SwapChildren<Self>> + Default>(
        self,
    ) -> RtlPostOrderIter<Self, S> {
        SwapChildren(self)
            .post_order_iter_with_tracker(S::default())
            .map(PostOrderIterItem::unswap)
    }

    /// Visit parents before their children.
    fn pre_order_iter<S: SharingTracker<Self> + Default>(self) -> PreOrderIter<Self, S> {
        PreOrderIter {
            stack: vec![self],
            tracker: S::default(),
        }
    }

    /// Visit each node on entry and after each child, stopping descent at `max_depth`.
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

    /// Visit children from left to right before their parent.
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

    /// Traverse in post-order using an existing sharing tracker.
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
#[derive(Clone, Debug)]
pub struct SwapChildren<D>(D);

impl_dag_like!(impl [D: DagLike] SwapChildren<D> => D::Node {
    self => self.0.data();
    match self.0.as_dag_node() {
        Dag::Binary(l, r) => Dag::Binary(SwapChildren(r), SwapChildren(l)),
        d => d.map(SwapChildren),
    }
});

impl_dag_like!(impl [N: node::Marker] &'_ Node<N> => Node<N> { self => self; self.inner().as_dag() });
impl_dag_like!(impl [N: node::Marker] Arc<Node<N>> => Node<N> { self => self; self.inner().as_dag_arc() });

#[derive(Clone, Debug)]
struct IterStackItem<D> {
    elem: D,
    processed: bool,
    children: [Option<usize>; 2],
    // Parent stack index and the slot to fill when this node completes.
    parent: Option<(usize, usize)>,
}

impl<D> IterStackItem<D> {
    fn unprocessed(elem: D, parent: Option<(usize, usize)>) -> Self {
        Self {
            elem,
            processed: false,
            children: [None; 2],
            parent,
        }
    }
}

/// Visit the left child, the right child and then the parent.
#[derive(Clone, Debug)]
pub struct PostOrderIter<D, S> {
    index: usize,
    stack: Vec<IterStackItem<D>>,
    tracker: S,
}

/// A node and its indices in post-order.
#[derive(Clone, Debug)]
pub struct PostOrderIterItem<D> {
    /// The visited node.
    pub node: D,
    /// The index of this node.
    pub index: usize,
    /// The index of this node's left child, if it has one.
    pub left_index: Option<usize>,
    /// The index of this node's right child, if it has one.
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

impl<D: DagLike, S: SharingTracker<D>> PostOrderIter<D, S> {
    fn descend(&mut self, mut parent: IterStackItem<D>) {
        let mut pending = match parent.elem.as_dag_node() {
            Dag::Nullary => [None, None],
            Dag::Unary(child) => [Some(child), None],
            Dag::Binary(left, right) => [Some(left), Some(right)],
        };
        for (child, index) in pending.iter_mut().zip(&mut parent.children) {
            *index = child
                .as_ref()
                .and_then(|node| self.tracker.seen_before(node));
            if index.is_some() {
                *child = None;
            }
        }

        // Push the right child first so the left child is visited first.
        let parent_index = self.stack.len();
        parent.processed = true;
        self.stack.push(parent);
        for (slot, child) in pending.into_iter().enumerate().rev() {
            if let Some(node) = child {
                self.stack
                    .push(IterStackItem::unprocessed(node, Some((parent_index, slot))));
            }
        }
    }
}

impl<D: DagLike, S: SharingTracker<D>> Iterator for PostOrderIter<D, S> {
    type Item = PostOrderIterItem<D>;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(current) = self.stack.pop() {
            if !current.processed {
                self.descend(current);
                continue;
            }

            // The left subtree may have visited a pending right child.
            let seen = self.tracker.record(&current.elem, self.index);
            let index = seen.unwrap_or(self.index);
            match current.parent {
                None => assert!(self.stack.is_empty()),
                Some((parent, slot)) => {
                    let entry = &mut self.stack[parent];
                    assert!(entry.processed);
                    entry.children[slot] = Some(index);
                }
            }
            if seen.is_some() {
                continue;
            }

            self.index += 1;
            let [left_index, right_index] = current.children;
            return Some(PostOrderIterItem {
                node: current.elem,
                index,
                left_index,
                right_index,
            });
        }
        None
    }
}

impl<'a, N: node::Marker, S: SharingTracker<&'a Node<N>> + Clone> PostOrderIter<&'a Node<N>, S> {
    /// Adapt the iterator to only yield witnesses.
    pub fn into_witnesses(self) -> impl Iterator<Item = &'a N::Witness> + Clone {
        self.filter_map(|d| match d.node.inner() {
            node::Inner::Witness(v) => Some(v),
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

/// Visit each node before its children.
#[derive(Clone, Debug)]
pub struct PreOrderIter<D, S> {
    stack: Vec<D>,
    tracker: S,
}

impl<D: DagLike, S: SharingTracker<D>> Iterator for PreOrderIter<D, S> {
    type Item = D;

    fn next(&mut self) -> Option<Self::Item> {
        while let Some(top) = self.stack.pop() {
            if self.tracker.record(&top, 0).is_some() {
                continue;
            }
            match top.as_dag_node() {
                Dag::Nullary => {}
                Dag::Unary(child) => self.stack.push(child),
                Dag::Binary(left, right) => self.stack.extend([right, left]),
            }
            return Some(top);
        }
        None
    }
}

/// Yield each node on entry and again after each child.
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
            let count = top.node.n_children();
            if top.n_children_yielded >= count {
                return Some(top);
            }
            let next = top.n_children_yielded + 1;
            self.stack.push(PreOrderIterItem {
                n_children_yielded: next,
                is_complete: next == count,
                ..top.clone()
            });
            if self.max_depth.is_none_or(|max| top.depth < max) {
                let child = match top.n_children_yielded {
                    0 => top.node.left_child(),
                    _ => top.node.right_child(),
                }
                .expect("child count matches the node");
                self.stack.push(PreOrderIterItem::initial(
                    child,
                    top.depth + 1,
                    Some(top.node.clone()),
                ));
            }
            return Some(top);
        }
        None
    }
}

/// A node and its progress through a verbose pre-order traversal.
#[derive(Clone, Debug)]
pub struct PreOrderIterItem<D> {
    /// The visited node.
    pub node: D,
    /// The parent of this node (`None` for the initial node).
    pub parent: Option<D>,
    /// The index when the element was first yielded.
    pub index: usize,
    /// The distance of this element from the initial node (0 for root).
    pub depth: usize,
    /// How many of this item's children have been yielded.
    pub n_children_yielded: usize,
    /// Whether this is the node's final visit.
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
