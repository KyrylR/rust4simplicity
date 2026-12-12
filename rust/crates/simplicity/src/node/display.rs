// SPDX-License-Identifier: MIT OR Apache-2.0

use std::fmt;
use std::sync::OnceLock;

use crate::dag::{Dag, DagLike, InternalSharing, MaxSharing, NoSharing, SharingTracker};
use crate::encode;
use crate::node::{Inner, Marker, Node};

/// Convenience structure for displaying a Simplicity expression with its witness.
pub struct Display<'n, M: Marker> {
    node: &'n Node<M>,
    #[cfg_attr(not(feature = "base64"), allow(dead_code))]
    prog_bytes: OnceLock<Vec<u8>>,
    wit_bytes: OnceLock<Vec<u8>>,
}

impl<'n, M: Marker> From<&'n Node<M>> for Display<'n, M> {
    fn from(node: &'n Node<M>) -> Self {
        Self {
            node,
            prog_bytes: OnceLock::new(),
            wit_bytes: OnceLock::new(),
        }
    }
}

impl<'n, M: Marker> Display<'n, M> {
    /// Display the program in base64.
    #[cfg(feature = "base64")]
    pub fn program(&self) -> impl fmt::Display + '_ {
        use crate::base64::{display::Base64Display, engine::general_purpose};
        let bytes = self
            .prog_bytes
            .get_or_init(|| self.node.to_vec_without_witness());
        Base64Display::new(bytes, &general_purpose::STANDARD)
    }
}

impl<'n, M: Marker<Witness = crate::Value>> Display<'n, M> {
    /// Display the witness data in hex.
    pub fn witness(&self) -> impl fmt::Display + '_ {
        use crate::hex::DisplayHex;
        let bytes = self.wit_bytes.get_or_init(|| {
            crate::write_to_vec(|w| {
                encode::encode_witness(
                    self.node
                        .post_order_iter::<MaxSharing<M>>()
                        .into_witnesses(),
                    w,
                )
            })
        });
        bytes.as_hex()
    }
}

/// Display a Simplicity expression as a linear string (without sharing).
///
/// Applies readability shorthands: `pair`/`comp` infix (`&`, `;`), booleans
/// (`false`, `true`), and `take`/`drop`/`iden` selectors (`O`, `I`, `H`).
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
        for data in self.0.verbose_pre_order_iter::<NoSharing>(None) {
            match data.n_children_yielded {
                1 => match data.node.inner() {
                    Inner::Comp(..) => f.write_str("; ")?,
                    Inner::Pair(..) => f.write_str(" & ")?,
                    Inner::Case(..) => f.write_str(") (")?,
                    x => debug_assert!(matches!(x.as_dag(), Dag::Unary(..))),
                },
                2 => {
                    debug_assert!(matches!(data.node.inner().as_dag(), Dag::Binary(..)));
                    if data.parent.is_some() {
                        f.write_str(")")?;
                    }
                }
                n => {
                    debug_assert_eq!(n, 0, "Combinators are nullary, unary or binary");
                    let parent = data.parent.map(Node::inner);
                    match data.node.inner() {
                        Inner::Jet(jet) => write!(f, "jet_{jet} ")?,
                        Inner::Word(value) => write!(f, "const {value} ")?,
                        inner => f.write_str(match inner {
                            Inner::Iden
                                if matches!(parent, Some(Inner::Take(..) | Inner::Drop(..))) =>
                            {
                                "H"
                            }
                            Inner::Take(c) if is_take_drop_iden(c) => "O",
                            Inner::Drop(c) if is_take_drop_iden(c) => "I",
                            Inner::Iden => "iden",
                            Inner::Take(..) => "take ",
                            Inner::Drop(..) => "drop ",
                            Inner::Unit
                                if matches!(parent, Some(Inner::InjL(..) | Inner::InjR(..))) =>
                            {
                                ""
                            }
                            Inner::InjL(c) if matches!(c.inner(), Inner::Unit) => "false",
                            Inner::InjR(c) if matches!(c.inner(), Inner::Unit) => "true",
                            Inner::Unit => "unit",
                            Inner::InjL(..) => "injl ",
                            Inner::InjR(..) => "injr ",
                            Inner::Comp(..) | Inner::Pair(..) => "",
                            Inner::Case(..) => "case ",
                            Inner::AssertL(..) => "assertl ",
                            Inner::AssertR(..) => "assertr ",
                            Inner::Disconnect(..) => "disconnect ",
                            Inner::Witness(..) => "witness ",
                            Inner::Fail(..) => "fail",
                            Inner::Jet(_) | Inner::Word(_) => unreachable!(),
                        })?,
                    }
                    if data.parent.is_some()
                        && matches!(data.node.inner().as_dag(), Dag::Binary(..))
                    {
                        f.write_str("(")?;
                    }
                }
            }
        }
        Ok(())
    }
}

fn is_take_drop_iden<M: Marker>(node: &Node<M>) -> bool {
    node.pre_order_iter::<InternalSharing>()
        .all(|n| matches!(n.inner(), Inner::Take(..) | Inner::Drop(..) | Inner::Iden))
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
    /// No sharing: every use of a node is visited separately.
    None,
    /// Internal sharing: nodes shared within the expression are visited once.
    Internal,
    /// Maximum sharing: maximize sharing across the entire expression.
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
    pub fn to_dot_string(&self) -> String
    where
        &'a Node<M>: DagLike,
    {
        self.render_to_string(GraphFormat::Dot)
    }

    /// Render as a Mermaid string using the stored sharing level.
    pub fn to_mermaid_string(&self) -> String
    where
        &'a Node<M>: DagLike,
    {
        self.render_to_string(GraphFormat::Mermaid)
    }

    fn render_to_string(&self, format: GraphFormat) -> String
    where
        &'a Node<M>: DagLike,
    {
        let mut result = String::new();
        match self.render(format, &mut result) {
            Ok(()) => result,
            Err(e) => format!("Could not display as string: {e}"),
        }
    }

    fn render<W: fmt::Write>(&self, graph_format: GraphFormat, w: &mut W) -> fmt::Result
    where
        &'a Node<M>: DagLike,
    {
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
            let label = match data.node.inner() {
                Inner::Witness(_) => format!("witness({})", data.index),
                Inner::Word(word) => format!("word({})", shorten(word.to_string(), 12)),
                inner => inner.to_string(),
            };
            match (graph_format, data.node.inner()) {
                (GraphFormat::Dot, _) => writeln!(w, "  node{}[label=\"{label}\"];", data.index)?,
                (GraphFormat::Mermaid, Inner::Case(..)) => {
                    writeln!(w, "  node{}{{\"{label}\"}}", data.index)?
                }
                (GraphFormat::Mermaid, _) => writeln!(w, "  node{}[\"{label}\"]", data.index)?,
            }
            for child in [data.left_index, data.right_index].into_iter().flatten() {
                writeln!(w, "  node{}{edge}node{child}{semi}", data.index)?;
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

fn shorten(s: String, max_len: usize) -> String {
    let chars: Vec<char> = s.chars().collect();
    if chars.len() <= max_len {
        return s;
    }
    let avail = max_len.saturating_sub(3);
    let start: String = chars[..avail.div_ceil(2)].iter().collect();
    let end: String = chars[chars.len() - avail / 2..].iter().collect();
    format!("{start}...{end}")
}

#[cfg(all(test, feature = "human_encoding"))]
mod tests {
    use crate::RedeemNode;
    use crate::human_encoding::Forest;
    use crate::jet::Core;
    use crate::types;
    use std::collections::HashMap;
    use std::sync::Arc;

    fn parse_program(s: &str) -> Arc<RedeemNode> {
        types::Context::with_context(|ctx| {
            let empty_witness = HashMap::new();
            Forest::parse::<Core>(s)
                .unwrap()
                .to_witness_node(&ctx, &empty_witness)
                .unwrap()
                .finalize_unpruned()
                .unwrap()
        })
    }

    #[test]
    fn display_boolean() {
        let s = "
            false := injl unit
            true := injr unit
            main := comp pair false true unit";
        let program = parse_program(s);
        assert_eq!("(false & true); unit", program.display_expr().to_string())
    }

    #[test]
    fn display_oih() {
        let s = "
            oih := take drop iden
            input := pair (pair unit unit) unit
            output := unit
            main := comp input (comp (pair oih (take unit)) output)";
        let program = parse_program(s);
        assert_eq!(
            "((unit & unit) & unit); ((OIH & take unit); unit)",
            program.display_expr().to_string()
        )
    }

    #[test]
    fn display_as_dot() {
        let s = "
            oih := take drop iden
            input := pair (pair unit unit) unit
            output := unit
            main := comp input (comp (pair oih (take unit)) output)";
        let program = parse_program(s);
        let str = program
            .display_as_dot()
            .to_string()
            .replace(" ", "")
            .replace("\n", "");
        let expected = "
        digraph G {
ordering=\"out\";
  node0[label=\"unit\"];
  node1[label=\"unit\"];
  node2[label=\"pair\"];
  node2->node0;
  node2->node1;
  node3[label=\"unit\"];
  node4[label=\"pair\"];
  node4->node2;
  node4->node3;
  node5[label=\"iden\"];
  node6[label=\"drop\"];
  node6->node5;
  node7[label=\"take\"];
  node7->node6;
  node8[label=\"unit\"];
  node9[label=\"take\"];
  node9->node8;
  node10[label=\"pair\"];
  node10->node7;
  node10->node9;
  node11[label=\"unit\"];
  node12[label=\"comp\"];
  node12->node10;
  node12->node11;
  node13[label=\"comp\"];
  node13->node4;
  node13->node12;
}"
        .replace(" ", "")
        .replace("\n", "");

        assert_eq!(str, expected);
    }
}
