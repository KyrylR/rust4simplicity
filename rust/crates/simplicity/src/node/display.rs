// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fmt;
use std::sync::OnceLock;

use crate::dag::{Dag, DagLike, InternalSharing, MaxSharing, NoSharing, SharingTracker};
use crate::encode;
use crate::node::{Inner, Marker, Node};

/// A program and its witness data, encoded on first use.
pub struct Display<'n, M: Marker> {
    node: &'n Node<M>,
    #[cfg(feature = "base64")]
    prog_bytes: OnceLock<Vec<u8>>,
    wit_bytes: OnceLock<Vec<u8>>,
}

impl<'n, M: Marker> From<&'n Node<M>> for Display<'n, M> {
    fn from(node: &'n Node<M>) -> Self {
        Self {
            node,
            #[cfg(feature = "base64")]
            prog_bytes: OnceLock::new(),
            wit_bytes: OnceLock::new(),
        }
    }
}

#[cfg(feature = "base64")]
impl<M: Marker> Display<'_, M> {
    /// Display the program in base64.
    pub fn program(&self) -> impl fmt::Display + '_ {
        use crate::base64::{display::Base64Display, engine::general_purpose};

        let bytes = self
            .prog_bytes
            .get_or_init(|| self.node.to_vec_without_witness());
        Base64Display::new(bytes, &general_purpose::STANDARD)
    }
}

impl<M: Marker<Witness = crate::Value>> Display<'_, M> {
    /// Display the witness data in hex.
    pub fn witness(&self) -> impl fmt::Display + '_ {
        use crate::hex::DisplayHex;

        let bytes = self.wit_bytes.get_or_init(|| {
            let witnesses = self
                .node
                .post_order_iter::<MaxSharing<M>>()
                .into_witnesses();
            crate::write_to_vec(|w| encode::encode_witness(witnesses, w))
        });

        bytes.as_hex()
    }
}

/// Display an expression without sharing.
///
/// The display uses `&` for pairs, `;` for composition and `false` and `true` for booleans.
/// Selectors abbreviate `take`, `drop` and `iden` as `O`, `I` and `H` respectively.
pub struct DisplayExpr<'a, M: Marker>(&'a Node<M>);

impl<'a, M: Marker> From<&'a Node<M>> for DisplayExpr<'a, M> {
    fn from(node: &'a Node<M>) -> Self {
        Self(node)
    }
}

impl<'a, M: Marker> fmt::Display for DisplayExpr<'a, M>
where
    &'a Node<M>: DagLike,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use Inner::*;

        let mut selector = false;

        for data in self.0.verbose_pre_order_iter::<NoSharing>(None) {
            let inner = data.node.inner();
            let parent = data.parent.map(Node::inner);

            if data.n_children_yielded != 0 {
                match (data.n_children_yielded, inner) {
                    (1, Comp(..)) => f.write_str("; ")?,
                    (1, Pair(..)) => f.write_str(" & ")?,
                    (1, Case(..)) => f.write_str(") (")?,
                    (1, _) => debug_assert!(matches!(inner.as_dag(), Dag::Unary(..))),
                    (2, _) if parent.is_some() => f.write_str(")")?,
                    _ => {}
                }
                continue;
            }

            // Only the head of a take/drop chain needs to look ahead to its end.
            let in_chain = matches!(parent, Some(Take(_) | Drop(_)));
            if !in_chain && let Take(child) | Drop(child) = inner {
                let mut tail = child.inner();
                while let Take(next) | Drop(next) = tail {
                    tail = next.inner();
                }
                selector = matches!(tail, Iden);
            }

            match inner {
                Take(_) if selector => f.write_str("O")?,
                Drop(_) if selector => f.write_str("I")?,
                Iden if in_chain => f.write_str("H")?,
                InjL(c) if matches!(c.inner(), Unit) => f.write_str("false")?,
                InjR(c) if matches!(c.inner(), Unit) => f.write_str("true")?,
                Unit if matches!(parent, Some(InjL(_) | InjR(_))) => {}
                Comp(..) | Pair(..) => {}
                Jet(jet) => write!(f, "jet_{jet} ")?,
                Word(value) => write!(f, "const {value} ")?,
                Iden | Unit | Fail(..) => write!(f, "{inner}")?,
                _ => write!(f, "{inner} ")?,
            }

            if parent.is_some() && matches!(inner.as_dag(), Dag::Binary(..)) {
                f.write_str("(")?;
            }
        }

        Ok(())
    }
}

impl<'a, M: Marker> fmt::Debug for DisplayExpr<'a, M>
where
    &'a Node<M>: DagLike,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// The output format for [`DisplayAsGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GraphFormat {
    /// Graphviz DOT format.
    Dot,
    /// Mermaid diagram format.
    Mermaid,
}

/// The node-sharing level for [`DisplayAsGraph`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SharingLevel {
    /// Visit every use of a node separately.
    None,
    /// Visit each distinct node allocation once.
    Internal,
    /// Visit nodes with the same sharing ID only once.
    Max,
}

/// Display a Simplicity expression as a graph in a chosen format.
pub struct DisplayAsGraph<'a, M: Marker> {
    node: &'a Node<M>,
    /// Output format (DOT or Mermaid).
    pub format: GraphFormat,
    /// Node-sharing level used when rendering.
    pub sharing: SharingLevel,
}

impl<'a, M: Marker> DisplayAsGraph<'a, M> {
    /// Create a new `DisplayAsGraph` with the given format and sharing level.
    pub fn new(node: &'a Node<M>, format: GraphFormat, sharing: SharingLevel) -> Self {
        Self {
            node,
            format,
            sharing,
        }
    }

    /// Render as a Graphviz DOT string using the stored sharing level.
    pub fn to_dot_string(&self) -> String {
        self.render_to_string(GraphFormat::Dot)
    }

    /// Render as a Mermaid string using the stored sharing level.
    pub fn to_mermaid_string(&self) -> String {
        self.render_to_string(GraphFormat::Mermaid)
    }

    fn render_to_string(&self, format: GraphFormat) -> String {
        let mut result = String::new();
        match self.render(format, &mut result) {
            Ok(()) => result,
            Err(e) => format!("Could not display as string: {e}"),
        }
    }

    fn render<W: fmt::Write>(&self, graph_format: GraphFormat, w: &mut W) -> fmt::Result {
        match self.sharing {
            SharingLevel::None => self.render_with::<NoSharing, _>(graph_format, w),
            SharingLevel::Internal => self.render_with::<InternalSharing, _>(graph_format, w),
            SharingLevel::Max => self.render_with::<MaxSharing<M>, _>(graph_format, w),
        }
    }

    fn render_with<S, W>(&self, graph_format: GraphFormat, w: &mut W) -> fmt::Result
    where
        S: SharingTracker<&'a Node<M>> + Default,
        W: fmt::Write,
    {
        let (header, edge, semi, footer) = match graph_format {
            GraphFormat::Dot => ("digraph G {\nordering=\"out\";\n", "->", ";", "}\n"),
            GraphFormat::Mermaid => ("flowchart TD\n", " --> ", "", ""),
        };
        w.write_str(header)?;

        for data in self.node.post_order_iter::<S>() {
            let index = data.index;
            let inner = data.node.inner();
            let label = match inner {
                Inner::Witness(_) => format!("witness({index})"),
                Inner::Word(word) => format!("word({})", shorten_word(word)),
                inner => inner.to_string(),
            };

            match (graph_format, inner) {
                (GraphFormat::Dot, _) => writeln!(w, "  node{index}[label=\"{label}\"];")?,
                (GraphFormat::Mermaid, Inner::Case(..)) => {
                    writeln!(w, "  node{index}{{\"{label}\"}}")?
                }
                (GraphFormat::Mermaid, _) => writeln!(w, "  node{index}[\"{label}\"]")?,
            }

            for child in [data.left_index, data.right_index].into_iter().flatten() {
                writeln!(w, "  node{index}{edge}node{child}{semi}")?;
            }
        }

        w.write_str(footer)
    }
}

impl<'a, M: Marker> fmt::Display for DisplayAsGraph<'a, M>
where
    &'a Node<M>: DagLike,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.render(self.format, f)
    }
}

fn shorten_word(word: &crate::Word) -> String {
    // Word literals are ASCII, so each byte boundary is a character boundary.
    let mut label = word.to_string();
    if label.len() > 12 {
        label.replace_range(5..label.len() - 4, "...");
    }
    label
}

#[cfg(test)]
mod tests {
    #[cfg(feature = "human_encoding")]
    use std::collections::HashMap;
    #[cfg(feature = "human_encoding")]
    use std::sync::Arc;

    use super::shorten_word;
    use crate::Word;
    #[cfg(feature = "human_encoding")]
    use crate::human_encoding::Forest;
    #[cfg(feature = "human_encoding")]
    use crate::jet::Core;
    #[cfg(feature = "human_encoding")]
    use crate::node::{ConstructNode, CoreConstructible};
    #[cfg(feature = "human_encoding")]
    use crate::{RedeemNode, types};

    #[cfg(feature = "human_encoding")]
    fn parse_program(s: &str) -> Arc<RedeemNode> {
        types::Context::with_context(|ctx| {
            Forest::parse::<Core>(s)
                .unwrap()
                .to_witness_node(&ctx, &HashMap::new())
                .unwrap()
                .finalize_unpruned()
                .unwrap()
        })
    }

    #[test]
    fn word_labels_keep_both_ends() {
        assert_eq!(shorten_word(&Word::u32(0x12345678)), "0x12345678");
        assert_eq!(shorten_word(&Word::u64(0x123456789abcdef0)), "0x123...def0");
    }

    #[cfg(feature = "human_encoding")]
    #[test]
    fn long_selector_and_plain_chains() {
        type N<'b> = Arc<ConstructNode<'b>>;

        types::Context::with_context(|ctx| {
            let mut selector = N::iden(&ctx);
            let mut plain = N::unit(&ctx);
            for _ in 0..10_000 {
                selector = N::take(&N::drop_(&selector));
                plain = N::drop_(&N::take(&plain));
            }
            let pair = N::pair(&selector, &plain).unwrap();

            let expected = format!(
                "{}H & {}unit",
                "OI".repeat(10_000),
                "drop take ".repeat(10_000)
            );
            assert_eq!(pair.display_expr().to_string(), expected);
        });
    }

    #[cfg(feature = "human_encoding")]
    #[test]
    fn display_expr_and_dot() {
        let bool_prog =
            parse_program("false := injl unit true := injr unit main := comp pair false true unit");
        assert_eq!("(false & true); unit", bool_prog.display_expr().to_string());

        let oih_prog = parse_program(
            "oih := take drop iden input := pair (pair unit unit) unit output := unit \
             main := comp input (comp (pair oih (take unit)) output)",
        );
        assert_eq!(
            "((unit & unit) & unit); ((OIH & take unit); unit)",
            oih_prog.display_expr().to_string()
        );

        let expected = "digraphG{ordering=\"out\";\
            node0[label=\"unit\"];node1[label=\"unit\"];node2[label=\"pair\"];node2->node0;node2->node1;\
            node3[label=\"unit\"];node4[label=\"pair\"];node4->node2;node4->node3;\
            node5[label=\"iden\"];node6[label=\"drop\"];node6->node5;node7[label=\"take\"];node7->node6;\
            node8[label=\"unit\"];node9[label=\"take\"];node9->node8;node10[label=\"pair\"];node10->node7;node10->node9;\
            node11[label=\"unit\"];node12[label=\"comp\"];node12->node10;node12->node11;\
            node13[label=\"comp\"];node13->node4;node13->node12;}";
        assert_eq!(
            oih_prog
                .display_as_dot()
                .to_string()
                .replace([' ', '\n'], ""),
            expected
        );
    }
}
