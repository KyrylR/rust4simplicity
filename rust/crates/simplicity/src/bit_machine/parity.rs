// SPDX-License-Identifier: MIT OR Apache-2.0

//! Compare the callback path against execution by the core machine.
use super::*;
use crate::{
    BitCollector, BitIter, ConstructNode,
    jet::{Core, CoreEnv, Jet},
    node::CoreConstructible,
    types,
};

#[derive(Default)]
struct Capture {
    inputs: Vec<(Vec<u8>, usize)>,
    outputs: Vec<(Vec<u8>, usize)>,
    failed: bool,
}

impl ExecTracker for Capture {
    fn visit_node(&mut self, p: &RedeemNode, input: FrameIter, output: NodeOutput) {
        self.inputs
            .push(input.take(p.arrow().source.bit_width()).collect_bits());
        match output {
            NodeOutput::Success(bits) => self
                .outputs
                .push(bits.take(p.arrow().target.bit_width()).collect_bits()),
            NodeOutput::JetFailed => self.failed = true,
            NodeOutput::NonTerminal => {}
        }
    }
}

pub(crate) fn compare_catalog<E: JetEnvironment>(env: &E, jets: &[E::Jet]) {
    for jet in jets {
        let p = types::Context::with_context(|ctx| {
            Arc::<ConstructNode>::jet(&ctx, jet)
                .finalize_unpruned()
                .unwrap()
        });
        let input = Value::zero(&jet.source_ty().to_final());
        let machine = || {
            let mut m = BitMachine::for_program(&p).unwrap();
            m.input(&input).unwrap();
            m
        };
        let result = machine().exec(&p, env);
        let mut capture = Capture::default();
        let traced = machine().exec_with_tracker(&p, env, &mut capture);
        assert_eq!(
            capture.inputs,
            [input.iter_padded().collect_bits()],
            "{jet}"
        );
        match (result, traced) {
            (Ok(a), Ok(b)) => {
                assert_eq!(
                    a.iter_padded().collect_bits(),
                    b.iter_padded().collect_bits(),
                    "{jet}"
                );
                assert_eq!(capture.outputs, [a.iter_padded().collect_bits()], "{jet}");
            }
            (Err(ExecutionError::JetFailed(_)), Err(ExecutionError::JetFailed(_))) => {
                assert!(capture.failed)
            }
            (a, b) => panic!("mismatched execution of {jet}: {a:?}, {b:?}"),
        }
    }
}

#[test]
fn callback_stops_at_frame_boundary() {
    struct Bits;
    impl ExecTracker for Bits {
        fn visit_node(&mut self, _: &RedeemNode, input: FrameIter, output: NodeOutput) {
            assert_eq!(input.collect_bits(), (vec![0x80], 1));
            let NodeOutput::Success(bits) = output else {
                panic!("expected identity output")
            };
            assert_eq!(bits.collect_bits(), (vec![0x80], 1));
        }
    }
    let id = types::Context::with_context(|ctx| {
        let id = Arc::<ConstructNode>::iden(&ctx);
        ctx.unify(&id.arrow().source, &types::Type::two_two_n(&ctx, 0), "bit")
            .unwrap();
        id.finalize_unpruned().unwrap()
    });
    let mut machine = BitMachine::for_program(&id).unwrap();
    machine.input(&Value::u1(1)).unwrap();
    machine
        .exec_with_tracker(&id, &CoreEnv::new(), &mut Bits)
        .unwrap();
}

#[test]
fn core_callbacks() {
    compare_catalog(&CoreEnv::new(), &Core::ALL);
}

#[cfg(feature = "elements")]
#[test]
fn elements_callbacks() {
    compare_catalog(
        &crate::jet::elements::ElementsEnv::dummy(),
        &crate::jet::Elements::ALL,
    );
}

#[test]
fn disconnect_c90920749040() {
    let program = hex::decode_to_vec("c90920749040").unwrap();
    let p = RedeemNode::decode::<_, _, Core>(
        BitIter::from(program.as_slice()),
        BitIter::from(Vec::new()),
    )
    .unwrap();
    assert_eq!(
        p.ihr().to_string(),
        "85313720ee43ae0ee03f88b05e6d9e4494308c6897bdeb3e93b94559c3317484"
    );
    assert_eq!(p.to_vec_with_witness(), (program, Vec::new()));
    let a = Arena::new::<Core>(&p, InternalSharing::default()).unwrap();
    let totals = admission::consensus_bounds_profile_into(
        simplicity_core::codec::Profile::Core(false),
        &a.types,
        &a.nodes,
        &a.roots,
        64,
        &mut vec![admission::HIDDEN_BOUNDS; a.nodes.len()],
    )
    .unwrap();
    assert_eq!(totals.uwords, 13);
    let env = CoreEnv::new();
    let mut capture = Capture::default();
    let traced = BitMachine::for_program(&p)
        .unwrap()
        .exec_with_tracker(&p, &env, &mut capture)
        .unwrap();
    assert_eq!(
        traced,
        BitMachine::for_program(&p).unwrap().exec(&p, &env).unwrap()
    );
    assert!(capture.inputs.iter().any(|(_, width)| *width == 256));
}

#[test]
fn unaligned_jet_frames() {
    let p = types::Context::with_context(|ctx| {
        type N<'a> = Arc<ConstructNode<'a>>;
        let word = |n| N::const_word(&ctx, crate::Word::u32(n));
        let input = N::pair(&word(u32::MAX), &word(1)).unwrap();
        let add = N::comp(&input, &N::jet(&ctx, &Core::Add32)).unwrap();
        N::injr(&add).finalize_unpruned().unwrap()
    });
    let env = CoreEnv::new();
    let mut capture = Capture::default();
    let traced = BitMachine::for_program(&p)
        .unwrap()
        .exec_with_tracker(&p, &env, &mut capture)
        .unwrap();
    let normal = BitMachine::for_program(&p).unwrap().exec(&p, &env).unwrap();
    assert_eq!(
        traced.iter_padded().collect_bits(),
        normal.iter_padded().collect_bits()
    );
    assert_eq!(
        capture.outputs.last().unwrap(),
        &(vec![0x80, 0, 0, 0, 0], 33)
    );
}

pub(crate) fn recycled_padding<E: JetEnvironment>(env: &E, jet: E::Jet) {
    for mask in [0, 0x5555_5555, u32::MAX] {
        let p = types::Context::with_context(|ctx| {
            type N<'a> = Arc<ConstructNode<'a>>;
            let word = |n| N::const_word(&ctx, crate::Word::u32(n));
            let discard = N::comp(&word(mask), &N::unit(&ctx)).unwrap();
            let parse = N::comp(&word(u32::MAX), &N::jet(&ctx, &jet)).unwrap();
            let copy = N::comp(&parse, &N::iden(&ctx)).unwrap();
            N::comp(&discard, &copy)
                .unwrap()
                .finalize_unpruned()
                .unwrap()
        });
        let zero = Value::zero(&p.arrow().target);
        let mut m = BitMachine::for_program(&p).unwrap();
        assert_eq!(m.exec(&p, env).unwrap(), zero);
        let mut capture = Capture::default();
        assert_eq!(m.exec_with_tracker(&p, env, &mut capture).unwrap(), zero);
        let padded = zero.iter_padded().collect_bits();
        assert_eq!(capture.inputs.last(), Some(&padded));
        assert_eq!(
            capture.outputs.iter().rev().take(2).collect::<Vec<_>>(),
            [&padded, &padded]
        );
        assert_eq!(
            m.exec_with_tracker(&p, env, &mut SetTracker::default())
                .unwrap(),
            zero
        );
    }
}

#[test]
fn core_recycled_padding() {
    recycled_padding(&CoreEnv::new(), Core::ParseSequence);
}

#[test]
#[cfg(feature = "elements")]
fn elements_recycled_padding() {
    recycled_padding(
        &crate::jet::elements::ElementsEnv::dummy(),
        crate::jet::Elements::ParseSequence,
    );
}

#[test]
fn failed_assertions_keep_only_previous_visits() {
    use crate::node::Inner;
    for (right, same_hash) in [(false, false), (true, false), (false, true), (true, true)] {
        let p = types::Context::with_context(|ctx| {
            type N<'a> = Arc<ConstructNode<'a>>;
            let u = N::unit(&ctx);
            let input = N::pair(&if right { N::injr(&u) } else { N::injl(&u) }, &u).unwrap();
            let (l, r) = (N::take(&u), N::drop_(&u));
            let case = if same_hash {
                N::case(&l, &r)
            } else {
                N::case(&N::unit(&ctx), &N::unit(&ctx))
            }
            .unwrap();
            let assertion = if right {
                N::assertl(&l, r.cmr())
            } else {
                N::assertr(l.cmr(), &r)
            }
            .unwrap();
            let both = N::pair(&case, &assertion).unwrap();
            N::comp(&input, &both).unwrap().finalize_unpruned().unwrap()
        });
        let Inner::Comp(_, both) = p.inner() else {
            unreachable!()
        };
        let Inner::Pair(case, assertion) = both.inner() else {
            unreachable!()
        };
        let mut tracker = SetTracker::default();
        let result = BitMachine::for_program(&p).unwrap().exec_with_tracker(
            &p,
            &CoreEnv::new(),
            &mut tracker,
        );
        assert!(
            matches!(result, Err(ExecutionError::ReachedPrunedBranch(_))),
            "{right} {result:?} {}",
            p.arrow()
        );
        assert_eq!(tracker.contains_left(case.ihr()), !right);
        assert_eq!(tracker.contains_right(case.ihr()), right);
        assert_eq!(case.ihr() == assertion.ihr(), same_hash);
        assert_eq!(tracker.contains_left(assertion.ihr()), same_hash && !right);
        assert_eq!(tracker.contains_right(assertion.ihr()), same_hash && right);
    }
}

#[test]
fn trace_checks_its_budget_and_frames() {
    let p = types::Context::with_context(|ctx| {
        let unit = Arc::<ConstructNode>::unit(&ctx);
        Arc::<ConstructNode>::comp(&unit, &unit)
            .unwrap()
            .finalize_unpruned()
            .unwrap()
    });
    let a = Arena::new::<Core>(&p, InternalSharing::default()).unwrap();
    let mut m = BitMachine::for_program(&p).unwrap();
    let mut run = |limits| {
        m.trace(
            &a,
            &Run::Core(&CoreEnv::new()),
            &mut Capture::default(),
            &mut [],
            limits,
        )
    };
    let mut limits = trace::Limits::for_program(&p);
    limits.cost = 0;
    assert!(matches!(
        run(limits),
        Err(ExecutionError::LimitExceeded(LimitError::MaxStepsExceeded))
    ));
    let mut limits = trace::Limits::for_program(&p);
    limits.frames = 2;
    assert!(matches!(
        run(limits),
        Err(ExecutionError::LimitExceeded(LimitError::InvalidBounds))
    ));
}

#[test]
fn overlapping_move_clears_only_absent_payloads() {
    let v = Value::product(Value::none(Final::u16()), Value::u8(0x5a));
    for src in 3..=11 {
        let mut data = [0xff; 5];
        machine::set_bit(&mut data, src, 0).unwrap();
        machine::write_bytes_bits(&mut data, src + 17, &[0x5a]).unwrap();
        let before = data;
        trace::transfer(&mut data, src, 3, v.ty()).unwrap();
        assert_eq!(
            Value::from_padded_bits(&mut frame_iter(&data, frame(3, 25)), v.ty()).unwrap(),
            v
        );
        for i in (0..3).chain(28..40) {
            assert_eq!(machine::get_bit(&data, i), machine::get_bit(&before, i));
        }
    }
}
