// SPDX-License-Identifier: MIT OR Apache-2.0

//! The Simplicity Human-Readable Encoding
//!
//! This module provides the ability to decode and encode [`NamedCommitNode`]s
//! in a human-readable format.
//!

mod error;
mod named_node;
mod parse;

use crate::dag::{DagLike, InternalSharing, PostOrderIterItem};
use crate::jet::Jet;
use crate::node::{CommitNode, Inner, NoWitness};
use crate::types;
use crate::{ConstructNode, Value};

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::sync::Arc;

pub use self::error::{Error, ErrorSet};
pub use self::named_node::NamedCommitNode;

/// Line/column pair
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Default, Hash)]
pub struct Position {
    line: usize,
    column: usize,
}

impl Position {
    /// Create a new position from line and column.
    pub fn new(line: usize, column: usize) -> Self {
        Position { line, column }
    }
}

/// For named construct nodes, we abuse the `witness` combinator to support typed holes.
///
/// We do this because `witness` nodes have free source and target arrows, and
/// allow us to store arbitrary data in them using the generic witness type of
/// the node. Holes are characterized entirely by their source and target type,
/// just like witnesses, and are labelled by their name.
#[derive(Debug, PartialEq, Eq, Clone, Hash)]
pub enum WitnessOrHole {
    /// This witness is an actual witness combinator (with no witness data attached,
    /// that comes later)
    Witness,
    /// This is a typed hole, with the given name.
    TypedHole(Arc<str>),
}

impl WitnessOrHole {
    pub fn shallow_clone(&self) -> Self {
        self.clone()
    }
}

impl From<&'_ NoWitness> for WitnessOrHole {
    fn from(_: &NoWitness) -> Self {
        WitnessOrHole::Witness
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Forest {
    roots: HashMap<Arc<str>, Arc<NamedCommitNode>>,
}

fn definition_text(
    name: &str,
    item: PostOrderIterItem<&NamedCommitNode>,
    names: &[Arc<str>],
) -> String {
    let inner = item.node.inner();
    let mut expr = match inner {
        Inner::AssertR(cmr, _) => format!("{name} := assertr #{cmr}"),
        Inner::Fail(entropy) => format!("{name} := fail 0x{entropy}"),
        Inner::Jet(j) => format!("{name} := jet_{j}"),
        Inner::Word(word) => format!("{name} := const {word}"),
        _ => format!("{name} := {inner}"),
    };
    for i in [item.left_index, item.right_index].into_iter().flatten() {
        write!(expr, " {}", names[i]).unwrap();
    }
    match inner {
        Inner::AssertL(_, cmr) => write!(expr, " #{cmr}").unwrap(),
        Inner::Disconnect(_, hole) => write!(expr, " ?{hole}").unwrap(),
        _ => {}
    }
    expr
}

fn write_section(
    out: &mut String,
    title: &str,
    lines: &[(&NamedCommitNode, String, String)],
    is_program: bool,
) {
    if lines.is_empty() {
        return;
    }
    writeln!(out, "--------------\n-- {title}\n--------------").unwrap();
    let expr_w = lines.iter().map(|(_, expr, _)| expr.len()).max().unwrap();
    let arrow_w = lines.iter().map(|(_, _, arrow)| arrow.len()).max().unwrap();
    for (i, (node, expr, arrow)) in lines.iter().enumerate() {
        if is_program && i + 1 == lines.len() {
            out.push('\n');
        }
        write!(out, "\n-- CMR: {}\n-- IHR: ", node.cmr()).unwrap();
        match node.ihr() {
            Some(ihr) => writeln!(out, "{ihr}").unwrap(),
            None => out.push_str("[undetermined]\n"),
        }
        writeln!(out, "{expr:expr_w$} {arrow:arrow_w$}").unwrap();
    }
    if !is_program {
        out.push('\n');
    }
}

impl Forest {
    /// Parses a forest from a string
    pub fn parse<J: Jet>(s: &str) -> Result<Self, ErrorSet> {
        parse::parse::<J>(s).map(|roots| Forest { roots })
    }

    /// Parses a program from a bytestring
    pub fn from_program(root: Arc<CommitNode>) -> Self {
        Forest {
            roots: HashMap::from([("main".into(), NamedCommitNode::from_node(&root))]),
        }
    }

    /// Accessor for the map of roots of this forest
    pub fn roots(&self) -> &HashMap<Arc<str>, Arc<NamedCommitNode>> {
        &self.roots
    }

    /// Serialize the program in human-readable form
    pub fn string_serialize(&self) -> String {
        let mut roots: Vec<_> = self.roots.values().map(Arc::as_ref).collect();
        roots.sort_unstable_by_key(|root| root.name());
        let mut reserved = HashSet::new();
        for item in roots
            .iter()
            .flat_map(|root| root.post_order_iter::<InternalSharing>())
        {
            reserved.insert(item.node.name().as_ref());
            if let Inner::Disconnect(_, hole) = item.node.inner() {
                reserved.insert(hole.as_ref());
            }
        }
        // Separate roots can specialize a shared name to different types.
        let mut defined = HashSet::new();
        let mut suffix = 0;
        let mut claim_name = |name: &Arc<str>| {
            if defined.insert(Arc::clone(name)) {
                return Arc::clone(name);
            }
            let base = if parse::ast::is_keyword(&format!("{name}_0")) {
                "expr"
            } else {
                name.as_ref()
            };
            loop {
                suffix += 1;
                let candidate = format!("{base}_{suffix}");
                if !parse::ast::is_keyword(&candidate) && !reserved.contains(candidate.as_str()) {
                    return candidate.into();
                }
            }
        };

        // Preserve every root and every witness name. For complete subtrees
        // apply the same IHR sharing rule across the entire forest.
        #[derive(PartialEq, Eq, Hash)]
        enum Definition<'a> {
            Named(&'a NamedCommitNode),
            Shared(crate::Ihr),
        }
        let mut emitted = HashMap::new();
        let mut witnesses = Vec::new();
        let mut constants = Vec::new();
        let mut program = Vec::new();
        for root in roots {
            let mut names = Vec::new();
            for data in root.post_order_iter::<InternalSharing>() {
                let node = data.node;
                let key = match node.ihr() {
                    Some(id) if !std::ptr::eq(root, node) => Definition::Shared(id),
                    _ => Definition::Named(node),
                };
                if let Some(name) = emitted.get(&key) {
                    names.push(Arc::clone(name));
                    continue;
                }
                let name = claim_name(node.name());
                emitted.insert(key, Arc::clone(&name));
                let expr = definition_text(&name, data, &names);
                names.push(name);
                let arrow = node.arrow();
                let arrow_str = format!(": {} -> {}", arrow.source, arrow.target).replace('×', "*");
                let section = match node.inner() {
                    Inner::Witness(..) => &mut witnesses,
                    Inner::Word(..) => &mut constants,
                    _ => &mut program,
                };
                section.push((node, expr, arrow_str));
            }
        }

        let mut out = String::new();
        write_section(&mut out, "Witnesses", &witnesses, false);
        write_section(&mut out, "Constants", &constants, false);
        write_section(&mut out, "Program code", &program, true);
        out
    }

    /// Convert the forest into a witness node.
    ///
    /// Returns `None` if the root is missing or cannot be populated.
    /// Use [`Self::try_to_witness_node`] to inspect the error.
    pub fn to_witness_node<'brand>(
        &self,
        inference_context: &types::Context<'brand>,
        witness: &HashMap<Arc<str>, Value>,
    ) -> Option<Arc<ConstructNode<'brand>>> {
        self.try_to_witness_node(inference_context, witness).ok()
    }

    /// Populate the main root with witnesses and reachable disconnect branches.
    pub fn try_to_witness_node<'brand>(
        &self,
        inference_context: &types::Context<'brand>,
        witness: &HashMap<Arc<str>, Value>,
    ) -> Result<Arc<ConstructNode<'brand>>, Error> {
        self.roots
            .get("main")
            .ok_or(Error::NoMain)?
            .try_to_construct_node(inference_context, witness, self.roots())
    }
}

#[cfg(test)]
mod tests {
    use super::{Error, ErrorSet, Forest, Position};
    use crate::{
        BitMachine, Value,
        jet::{Core, CoreEnv, Jet},
        node::Inner,
        types,
    };
    use std::{collections::HashMap, fmt::Write as _, sync::Arc};

    fn round_trip<J: Jet>(input: &str) -> String {
        let forest = Forest::parse::<J>(input).unwrap();
        let text = forest.string_serialize();
        let reparsed = Forest::parse::<J>(&text).unwrap();
        assert_eq!(forest, reparsed, "{input}");
        assert_eq!(text, reparsed.string_serialize(), "{input}");
        text
    }

    #[test]
    fn error_context_and_nesting_limits() {
        for (src, pos, exp) in [
            ("", Position::default(), "end of input"),
            ("", Position::new(1, 1), "could not parse"),
            ("échec", Position::new(1, 1), "échec"),
            ("first\nsecond", Position::new(1, 1), "first"),
            ("first\nsecond", Position::new(2, 1), "second"),
        ] {
            let mut err = ErrorSet::single(pos, Error::ParseFailed(None));
            err.add_context(src.into());
            assert!(err.to_string().contains(exp));
        }
        let mut eof = Forest::parse::<Core>("main :=").unwrap_err();
        eof.add_context("main :=".into());
        assert!(eof.to_string().contains("end of input"));

        for s in [
            format!("a := {}unit", "injl ".repeat(20_000)),
            format!("a := unit : {}1 -> 1", "(".repeat(20_000)),
            format!("a := unit : 1{} -> 1", "?".repeat(20_000)),
            format!("a := unit : 1{} -> 1", " * 1".repeat(20_000)),
        ] {
            assert!(matches!(
                Forest::parse::<Core>(&s).unwrap_err().first_error(),
                Some((_, Error::ParseFailed(Some(m)))) if m == "nesting limit exceeded"
            ));
        }

        let mut dup = String::from("n0 := witness\n");
        for n in 0..70 {
            writeln!(dup, "n{} := pair n{n} n{n}", n + 1).unwrap();
        }
        dup.push_str("main := comp n70 unit");
        assert!(matches!(
            Forest::parse::<Core>(&dup).unwrap_err().first_error(),
            Some((
                _,
                Error::WitnessDisconnectRepeated {
                    count: usize::MAX,
                    ..
                }
            ))
        ));
    }

    #[test]
    fn disconnect_holes_and_hidden_cmrs() {
        let hidden = crate::Cmr::from_byte_array([0xab; 32]);
        let hf = Forest::parse::<Core>(&format!(
            "l := assertl unit #{hidden} r := assertr #{hidden} unit"
        ))
        .unwrap();
        assert!(matches!(hf.roots()["l"].inner(), Inner::AssertL(_, h) if *h == hidden));
        assert!(matches!(hf.roots()["r"].inner(), Inner::AssertR(h, _) if *h == hidden));
        assert_eq!(hf, Forest::parse::<Core>(&hf.string_serialize()).unwrap());

        for s in [
            "main := comp (disconnect iden ?main) unit",
            "main := comp (disconnect iden ?alt) unit alt := comp (disconnect iden ?main) unit",
        ] {
            let f = Forest::parse::<Core>(s).unwrap();
            types::Context::with_context(|ctx| {
                let err = f.try_to_witness_node(&ctx, &HashMap::new());
                assert!(matches!(
                    err,
                    Err(Error::ParseFailed(Some(m))) if m.starts_with("cyclic disconnect hole")
                ));
                assert!(f.to_witness_node(&ctx, &HashMap::new()).is_none());
            });
        }
        let tf = Forest::parse::<Core>(
            "main := comp (disconnect (pair unit unit) ?alt) unit alt := jet_verify",
        )
        .unwrap();
        types::Context::with_context(|ctx| {
            assert!(matches!(
                tf.try_to_witness_node(&ctx, &HashMap::new()),
                Err(Error::TypeCheck(_))
            ));
        });
    }

    #[test]
    fn serialize_sharing_and_round_trips() {
        let eq_text = Forest::parse::<Core>("foo := comp unit unit main := comp unit unit")
            .unwrap()
            .string_serialize();
        assert_eq!(
            (
                eq_text.matches(":= unit ").count(),
                eq_text.matches(":= comp ").count()
            ),
            (1, 2)
        );

        let fail_src =
            "- := fail 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f\n";
        assert!(round_trip::<Core>(fail_src).contains("fail 0x00010203"));
        for valid in [
            format!("a := {}unit", "injl ".repeat(129)),
            format!(
                "x := {}unit\nmain := comp ({}x) unit\n",
                "injr ".repeat(65),
                "injr ".repeat(64)
            ),
            "jet := iden\na := comp (injl unit) jet\nb := comp unit jet".into(),
        ] {
            round_trip::<Core>(&valid);
        }
        for input in [
            "main := comp unit unit",
            "main := unit",
            "main := comp iden unit",
            "main := comp (disconnect iden ?disc) unit",
            "main := comp witness jet_verify",
            "- := ?h : (v + 2) * 2^2 -> 1\n",
            "- := ?\na: v+2 -> v\n",
            "- := ?h : v + (1 + w) -> 1\n",
            "- := ?h : v + (1 + (1 + w)) -> 1\n",
            "foo := unit\nmain := unit",
            "u := unit\nmain := comp u u",
            "u := unit\nfoo := comp u u\nmain := comp u u",
            "foo := comp unit unit\nmain := comp unit unit",
            "ut1 := iden\nmain := comp ut1 unit",
            "foo := comp iden unit : 1 -> 1\nmain := comp iden unit",
            "main := comp unit unit ut1 := iden",
            "u := unit a := comp u unit b := comp u unit",
            "u := comp unit unit a := comp u unit b := comp u unit",
            "u := unit a := comp (injl unit) u b := comp unit u",
            "a := comp (disconnect iden ?hole) unit hole := unit main := comp unit unit",
            "w := witness a := comp w unit b := comp w unit",
            "ut1 := comp unit unit ut2 := comp unit ut1 main := comp unit ut1",
            "main := comp (pair (pair (injl unit) unit) (pair (injr unit) unit)) \
             (comp (pair (take (case unit unit)) (drop (case unit unit))) unit)",
            "main := comp (pair (injl unit) unit) (case unit unit)",
        ] {
            round_trip::<Core>(input);
        }
        #[cfg(feature = "elements")]
        round_trip::<crate::jet::Elements>("main := comp jet_sig_all_hash unit");
        #[cfg(feature = "bitcoin")]
        round_trip::<crate::jet::Bitcoin>("main := comp jet_current_value unit");
    }

    #[test]
    fn witness_and_hole_execution() {
        let run = |s: &str, wit: &[(&str, Value)], expected_err: Option<&str>| {
            let map: HashMap<Arc<str>, Value> = wit
                .iter()
                .map(|(k, v)| (Arc::from(*k), v.clone()))
                .collect();
            let env = CoreEnv::new();
            types::Context::with_context(|ctx| {
                let res = Forest::parse::<Core>(s)
                    .unwrap()
                    .to_witness_node(&ctx, &map)
                    .unwrap()
                    .finalize_pruned(&env)
                    .map_err(|e| e.to_string())
                    .and_then(|p| {
                        BitMachine::for_program(&p)
                            .unwrap()
                            .exec(&p, &env)
                            .map_err(|e| e.to_string())
                    });
                assert_eq!(res.err().as_deref(), expected_err);
            });
        };
        let jet_err = Some("Jet failed during execution");
        let lt = "a := witness b := witness main := comp comp pair a b jet_lt_8 jet_verify";
        run(lt, &[("a", Value::u8(0)), ("b", Value::u8(1))], None);
        run(lt, &[("a", Value::u8(1)), ("b", Value::u8(1))], jet_err);
        run(
            "wit1 := witness : 1 -> 2^32 wit2 := witness : 1 -> 2^32 \
             wits_are_equal := comp (pair wit1 wit2) jet_eq_32 : 1 -> 2 \
             main := comp wits_are_equal jet_verify : 1 -> 1",
            &[("wit1", Value::u32(1337))],
            jet_err,
        );
        let pruned = "wit1 := witness : 1 -> 2 wit2 := witness : 1 -> 2^64 input := pair wit1 unit : 1 -> 2 * 1 \
            process := case (drop injr unit) (drop comp wit2 jet_all_64) : 2 * 1 -> 2 \
            main := comp input comp process jet_verify : 1 -> 1";
        run(pruned, &[("wit1", Value::u1(0))], None);
        run(pruned, &[("wit1", Value::u1(1))], jet_err);
        run(
            pruned,
            &[("wit1", Value::u1(1)), ("wit2", Value::u64(u64::MAX))],
            None,
        );
        run(
            "id1 := iden : 2^256 * 1 -> 2^256 * 1 main := comp (disconnect id1 ?hole) unit hole := unit",
            &[],
            None,
        );
        run(
            "wit1 := witness main := comp wit1 comp disconnect iden ?dis2 unit",
            &[],
            Some("disconnect node had one child (redeem time); must have two"),
        );
        let ovr =
            "wit1 := witness : 1 -> 2 wit2 := wit1 : 1 -> 2 main := comp wit2 jet_verify : 1 -> 1";
        run(ovr, &[("wit1", Value::u1(1))], jet_err);
        run(ovr, &[("wit2", Value::u1(1))], None);
    }
}
