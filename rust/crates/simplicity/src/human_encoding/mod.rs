// SPDX-License-Identifier: MIT OR Apache-2.0

//! The Simplicity Human-Readable Encoding
//!
//! This module provides the ability to decode and encode [`NamedCommitNode`]s
//! in a human-readable format.
//!

mod error;
mod named_node;
mod parse;

use crate::dag::{DagLike, InternalSharing};
use crate::jet::Jet;
use crate::node::{self, CommitNode, NoWitness};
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
        let mut sections = [vec![], vec![], vec![]];
        let mut roots: Vec<_> = self.roots.values().map(Arc::as_ref).collect();
        roots.sort_unstable_by_key(|root| root.name());
        let mut reserved = HashSet::new();
        for root in &roots {
            for data in root.post_order_iter::<InternalSharing>() {
                reserved.insert(Arc::clone(data.node.name()));
                if let node::Inner::Disconnect(_, hole) = data.node.inner() {
                    reserved.insert(Arc::clone(hole));
                }
            }
        }
        // Preserve every root and every witness name. For complete subtrees
        // apply the same IHR sharing rule across the entire forest.
        #[derive(PartialEq, Eq, Hash)]
        enum Definition<'a> {
            Named(&'a NamedCommitNode),
            Shared(crate::Ihr),
        }
        let mut emitted = HashMap::new();
        let mut defined = HashSet::new();
        let mut suffix = 0;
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
                // Separate roots can specialize a shared name to different types.
                let mut name = Arc::clone(node.name());
                if !defined.insert(Arc::clone(&name)) {
                    let base = if parse::ast::is_keyword(&format!("{}_0", node.name())) {
                        "expr"
                    } else {
                        node.name().as_ref()
                    };
                    loop {
                        suffix += 1;
                        name = format!("{base}_{suffix}").into();
                        if !parse::ast::is_keyword(&name) && reserved.insert(Arc::clone(&name)) {
                            break;
                        }
                    }
                }
                emitted.insert(key, Arc::clone(&name));
                let mut expr = match node.inner() {
                    node::Inner::AssertR(cmr, _) => format!("{name} := assertr #{cmr}"),
                    node::Inner::Fail(entropy) => format!("{name} := fail 0x{entropy}"),
                    node::Inner::Jet(j) => format!("{name} := jet_{j}"),
                    node::Inner::Word(word) => format!("{name} := const {word}"),
                    inner => format!("{name} := {inner}"),
                };
                for i in [data.left_index, data.right_index].into_iter().flatten() {
                    let _ = write!(expr, " {}", names[i]);
                }
                names.push(name);
                match node.inner() {
                    node::Inner::AssertL(_, cmr) => {
                        let _ = write!(expr, " #{cmr}");
                    }
                    node::Inner::Disconnect(_, hole) => {
                        let _ = write!(expr, " ?{hole}");
                    }
                    _ => {}
                }

                let arrow = node.arrow();
                let arrow_str = format!(": {} -> {}", arrow.source, arrow.target).replace('×', "*");
                let bucket = match node.inner() {
                    node::Inner::Witness(..) => 0,
                    node::Inner::Word(..) => 1,
                    _ => 2,
                };
                sections[bucket].push((node.cmr(), node.ihr(), expr, arrow_str));
            }
        }

        let mut ret = String::new();
        for (title, lines, is_program) in [
            ("Witnesses", &sections[0], false),
            ("Constants", &sections[1], false),
            ("Program code", &sections[2], true),
        ] {
            if lines.is_empty() {
                continue;
            }
            let _ = write!(ret, "--------------\n-- {title}\n--------------\n");
            let expr_w = lines.iter().map(|l| l.2.len()).max().unwrap();
            let arrow_w = lines.iter().map(|l| l.3.len()).max().unwrap();
            for (n, (cmr, ihr, expr, arrow)) in lines.iter().enumerate() {
                let sep = if is_program && n + 1 == lines.len() {
                    "\n\n"
                } else {
                    "\n"
                };
                let _ = write!(ret, "{sep}-- CMR: {cmr}\n-- IHR: ");
                match ihr {
                    Some(ihr) => {
                        let _ = writeln!(ret, "{ihr}");
                    }
                    None => ret.push_str("[undetermined]\n"),
                }
                let _ = writeln!(ret, "{expr:expr_w$} {arrow:arrow_w$}");
            }
            if !is_program {
                ret.push('\n');
            }
        }
        ret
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
    use crate::human_encoding::Forest;
    use crate::jet::{Core, CoreEnv, JetEnvironment};
    use crate::types;
    use crate::{BitMachine, Value};
    use std::collections::HashMap;
    use std::sync::Arc;

    #[test]
    fn error_locations_include_first_character_and_eof() {
        use super::{Error, ErrorSet, Position};
        for (src, pos, expected) in [
            ("", Position::default(), "end of input"),
            ("", Position::new(1, 1), "could not parse"),
            ("échec", Position::new(1, 1), "échec"),
            ("first\nsecond", Position::new(1, 1), "first"),
            ("first\nsecond", Position::new(2, 1), "second"),
        ] {
            let mut err = ErrorSet::single(pos, Error::ParseFailed(None));
            err.add_context(src.into());
            assert!(err.to_string().contains(expected));
        }
        let mut err = Forest::parse::<Core>("main :=").unwrap_err();
        err.add_context("main :=".into());
        assert!(err.to_string().contains("end of input"));
    }

    #[test]
    fn excessive_inline_nesting_is_rejected() {
        for s in [
            format!("a := {}unit", "injl ".repeat(20_000)),
            format!("a := unit : {}1 -> 1", "(".repeat(20_000)),
            format!("a := unit : 1{} -> 1", "?".repeat(20_000)),
            format!("a := unit : 1{} -> 1", " * 1".repeat(20_000)),
        ] {
            let err = Forest::parse::<Core>(&s).unwrap_err();
            assert!(matches!(
                err.first_error(),
                Some((_, super::Error::ParseFailed(Some(msg)))) if msg == "nesting limit exceeded"
            ));
        }
        // 129-step injl/injr chains (inline and multi-line) must parse, serialize, and reparse cleanly.
        for valid in [
            format!("a := {}unit", "injl ".repeat(129)),
            format!(
                "x := {}unit\nmain := comp ({}x) unit\n",
                "injr ".repeat(65),
                "injr ".repeat(64)
            ),
        ] {
            let forest = Forest::parse::<Core>(&valid).unwrap();
            let serialized = forest.string_serialize();
            assert_eq!(forest, Forest::parse::<Core>(&serialized).unwrap());
        }
    }

    #[test]
    fn colliding_jet_identifier_roundtrips_without_keyword_collision() {
        let src = "jet := iden\na := comp (injl unit) jet\nb := comp unit jet";
        let forest = Forest::parse::<Core>(src).unwrap();
        let serialized = forest.string_serialize();
        assert_eq!(forest, Forest::parse::<Core>(&serialized).unwrap());
    }

    #[test]
    fn shared_witness_count_saturates() {
        use std::fmt::Write;
        let mut input = String::from("n0 := witness\n");
        for n in 0..70 {
            writeln!(input, "n{} := pair n{n} n{n}", n + 1).unwrap();
        }
        input.push_str("main := comp n70 unit");
        let err = Forest::parse::<Core>(&input).unwrap_err();
        assert!(matches!(
            err.first_error(),
            Some((
                _,
                super::Error::WitnessDisconnectRepeated {
                    count: usize::MAX,
                    ..
                }
            ))
        ));
    }

    #[test]
    fn assertion_literals_keep_hidden_commitments() {
        use crate::node::Inner;
        let hidden = crate::Cmr::from_byte_array([0xab; 32]);
        let forest = Forest::parse::<Core>(&format!(
            "l := assertl unit #{hidden} r := assertr #{hidden} unit"
        ))
        .unwrap();
        assert!(matches!(forest.roots()["l"].inner(), Inner::AssertL(_, h) if *h == hidden));
        assert!(matches!(forest.roots()["r"].inner(), Inner::AssertR(h, _) if *h == hidden));
        assert_eq!(
            forest,
            Forest::parse::<Core>(&forest.string_serialize()).unwrap()
        );
    }

    #[test]
    fn disconnect_dependencies_are_fallible() {
        for s in [
            "main := comp (disconnect iden ?main) unit",
            "main := comp (disconnect iden ?alt) unit alt := comp (disconnect iden ?main) unit",
        ] {
            let forest = Forest::parse::<Core>(s).unwrap();
            types::Context::with_context(|ctx| {
                assert!(matches!(
                    forest.try_to_witness_node(&ctx, &HashMap::new()),
                    Err(super::Error::ParseFailed(Some(msg))) if msg.starts_with("cyclic disconnect hole")
                ));
                assert!(forest.to_witness_node(&ctx, &HashMap::new()).is_none());
            });
        }
        let forest = Forest::parse::<Core>(
            "main := comp (disconnect (pair unit unit) ?alt) unit alt := jet_verify",
        )
        .unwrap();
        types::Context::with_context(|ctx| {
            assert!(matches!(
                forest.try_to_witness_node(&ctx, &HashMap::new()),
                Err(super::Error::TypeCheck(_))
            ));
        });
    }

    #[test]
    fn equivalent_children_are_defined_once_across_roots() {
        let program =
            Forest::parse::<Core>("foo := comp unit unit main := comp unit unit").unwrap();
        let text = program.string_serialize();
        assert_eq!(text.matches(":= unit ").count(), 1);
        assert_eq!(text.matches(":= comp ").count(), 2);
    }

    #[test]
    fn shared_definitions_round_trip() {
        fn round_trip<J: crate::jet::Jet>(input: &str) {
            let forest = Forest::parse::<J>(input).unwrap();
            let text = forest.string_serialize();
            let reparsed = Forest::parse::<J>(&text).unwrap();
            assert_eq!(forest, reparsed, "{input}");
            assert_eq!(text, reparsed.string_serialize(), "{input}");
        }
        for input in [
            "main := comp unit unit",
            "main := unit",
            "main := comp iden unit",
            "main := comp (disconnect iden ?disc) unit",
            "main := comp witness jet_verify",
            "- := ?h : (v + 2) * 2^2 -> 1\n",
            "- := fail 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f\n",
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
            "main := comp (pair (pair (injl unit) unit) (pair (injr unit) unit)) (comp (pair (take (case unit unit)) (drop (case unit unit))) unit)",
            "main := comp (pair (injl unit) unit) (case unit unit)",
        ] {
            round_trip::<Core>(input);
        }
        #[cfg(feature = "elements")]
        round_trip::<crate::jet::Elements>("main := comp jet_sig_all_hash unit");
        #[cfg(feature = "bitcoin")]
        round_trip::<crate::jet::Bitcoin>("main := comp jet_current_value unit");
    }

    fn assert_finalize_ok<JE: JetEnvironment>(
        s: &str,
        witness: &HashMap<Arc<str>, Value>,
        env: &JE,
    ) {
        types::Context::with_context(|ctx| {
            let program = Forest::parse::<JE::Jet>(s)
                .expect("Failed to parse human encoding")
                .to_witness_node(&ctx, witness)
                .expect("Forest is missing expected root")
                .finalize_pruned(env)
                .expect("Failed to finalize");
            let mut mac = BitMachine::for_program(&program).expect("program has reasonable bounds");
            mac.exec(&program, env).expect("Failed to run program");
        });
    }

    fn assert_finalize_err<JE: JetEnvironment>(
        s: &str,
        witness: &HashMap<Arc<str>, Value>,
        env: &JE,
        err_msg: &'static str,
    ) {
        types::Context::with_context(|ctx| {
            let program = match Forest::parse::<JE::Jet>(s)
                .expect("Failed to parse human encoding")
                .to_witness_node(&ctx, witness)
                .expect("Forest is missing expected root")
                .finalize_pruned(env)
            {
                Ok(program) => program,
                Err(error) => {
                    assert_eq!(&error.to_string(), err_msg);
                    return;
                }
            };
            let mut mac = BitMachine::for_program(&program).expect("program has reasonable bounds");
            match mac.exec(&program, env) {
                Ok(_) => panic!("Execution is expected to fail"),
                Err(error) => assert_eq!(&error.to_string(), err_msg),
            }
        });
    }

    #[test]
    fn executed_witness_with_value() {
        let s = "
            a := witness
            b := witness
            main := comp
                comp
                    pair a b
                    jet_lt_8
                jet_verify
        ";

        let a_less_than_b = HashMap::from([
            (Arc::from("a"), Value::u8(0x00)),
            (Arc::from("b"), Value::u8(0x01)),
        ]);
        assert_finalize_ok::<CoreEnv>(s, &a_less_than_b, &CoreEnv::new());

        let b_greater_equal_a = HashMap::from([
            (Arc::from("a"), Value::u8(0x01)),
            (Arc::from("b"), Value::u8(0x01)),
        ]);
        assert_finalize_err::<CoreEnv>(
            s,
            &b_greater_equal_a,
            &CoreEnv::new(),
            "Jet failed during execution",
        );
    }

    #[test]
    fn executed_witness_without_value() {
        let witness = HashMap::from([(Arc::from("wit1"), Value::u32(1337))]);
        assert_finalize_err::<CoreEnv>(
            "
                wit1 := witness : 1 -> 2^32
                wit2 := witness : 1 -> 2^32

                wits_are_equal := comp (pair wit1 wit2) jet_eq_32 : 1 -> 2
                main := comp wits_are_equal jet_verify            : 1 -> 1
            ",
            &witness,
            &CoreEnv::new(),
            "Jet failed during execution",
        );
    }

    #[test]
    fn pruned_witness_without_value() {
        let s = "
            wit1 := witness : 1 -> 2
            wit2 := witness : 1 -> 2^64
            input := pair wit1 unit : 1 -> 2 * 1
            process := case (drop injr unit) (drop comp wit2 jet_all_64) : 2 * 1 -> 2
            main := comp input comp process jet_verify : 1 -> 1
        ";
        let wit2_is_pruned = HashMap::from([(Arc::from("wit1"), Value::u1(0))]);
        assert_finalize_ok::<CoreEnv>(s, &wit2_is_pruned, &CoreEnv::new());

        let wit2_is_missing = HashMap::from([(Arc::from("wit1"), Value::u1(1))]);
        assert_finalize_err::<CoreEnv>(
            s,
            &wit2_is_missing,
            &CoreEnv::new(),
            "Jet failed during execution",
        );

        let wit2_is_present = HashMap::from([
            (Arc::from("wit1"), Value::u1(1)),
            (Arc::from("wit2"), Value::u64(u64::MAX)),
        ]);
        assert_finalize_ok::<CoreEnv>(s, &wit2_is_present, &CoreEnv::new());
    }

    #[test]
    fn executed_hole_with_value() {
        let empty = HashMap::new();
        assert_finalize_ok::<CoreEnv>(
            "
                id1 := iden : 2^256 * 1 -> 2^256 * 1
                main := comp (disconnect id1 ?hole) unit
                hole := unit
            ",
            &empty,
            &CoreEnv::new(),
        );
    }

    #[test]
    fn executed_hole_without_value() {
        let empty = HashMap::new();
        assert_finalize_err::<CoreEnv>(
            "
                wit1 := witness
                main := comp wit1 comp disconnect iden ?dis2 unit
            ",
            &empty,
            &CoreEnv::new(),
            "disconnect node had one child (redeem time); must have two",
        );
    }

    #[test]
    fn string_serialize_round_trip() {
        // Regression test for issue #394: the type `Display` shorthand `A?`
        // (meaning `1 + A`) was not accepted by the parser, so re-parsing
        // serialized programs failed whenever a free type variable was
        // resolved to unit, making the source type `1 + 2`, displayed `2?`.
        let program = Forest::parse::<Core>("- := ?\na: v+2 -> v\n").expect("parse");
        let reserialize = program.string_serialize();
        let round_trip = Forest::parse::<Core>(&reserialize).unwrap_or_else(|e| {
            panic!("serialized program should re-parse: {}\n{}", e, reserialize)
        });
        assert_eq!(program, round_trip);

        // Same shorthand in nested and compound positions.
        for ty in ["(v + 2) * 2^2", "v + (1 + w)", "v + (1 + (1 + w))"] {
            let s = format!("- := ?h : {} -> 1\n", ty);
            let program = Forest::parse::<Core>(&s).expect("parse");
            let reserialize = program.string_serialize();
            let round_trip = Forest::parse::<Core>(&reserialize).unwrap_or_else(|e| {
                panic!("serialized program should re-parse: {}\n{}", e, reserialize)
            });
            assert_eq!(program, round_trip);
        }

        // Fail nodes serialize their entropy with a `0x` prefix, which the
        // lexer requires; previously they emitted bare hex and did not re-parse.
        let s = "- := fail 0x000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f\n";
        let program = Forest::parse::<Core>(s).expect("parse");
        let reserialize = program.string_serialize();
        assert!(
            reserialize.contains("fail 0x00010203"),
            "serialized program should contain 0x-prefixed entropy:\n{}",
            reserialize,
        );
        let round_trip = Forest::parse::<Core>(&reserialize).unwrap_or_else(|e| {
            panic!("serialized program should re-parse: {}\n{}", e, reserialize)
        });
        assert_eq!(program, round_trip);
    }

    #[test]
    fn witness_name_override() {
        let s = "
            wit1 := witness : 1 -> 2
            wit2 := wit1 : 1 -> 2
            main := comp wit2 jet_verify : 1 -> 1
        ";
        let wit1_populated = HashMap::from([(Arc::from("wit1"), Value::u1(1))]);
        assert_finalize_err::<CoreEnv>(
            s,
            &wit1_populated,
            &CoreEnv::new(),
            "Jet failed during execution",
        );

        let wit2_populated = HashMap::from([(Arc::from("wit2"), Value::u1(1))]);
        assert_finalize_ok::<CoreEnv>(s, &wit2_populated, &CoreEnv::new());
    }
}
