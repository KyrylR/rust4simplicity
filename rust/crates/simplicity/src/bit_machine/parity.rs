// SPDX-License-Identifier: MIT OR Apache-2.0

//! Compare the callback path against execution by the core machine.

use super::*;
use crate::{
    BitCollector, ConstructNode, Word,
    jet::{Core, CoreEnv, Jet},
    node::{CoreConstructible, Inner},
    types,
};

type N<'a> = Arc<ConstructNode<'a>>;

pub(crate) fn compare_catalog<E: JetEnvironment>(env: &E, jets: &[E::Jet]) {
    for jet in jets {
        let program =
            types::Context::with_context(|ctx| N::jet(&ctx, jet).finalize_unpruned().unwrap());
        let input = Value::zero(&jet.source_ty().to_final());
        let machine = || {
            let mut vm = BitMachine::for_program(&program).unwrap();
            vm.input(&input).unwrap();
            vm
        };

        let mut capture = Capture::default();
        let (direct, traced) = (
            machine().exec(&program, env),
            machine().exec_with_tracker(&program, env, &mut capture),
        );

        assert_eq!(
            capture.inputs,
            [input.iter_padded().collect_bits()],
            "{jet}"
        );
        match (direct, traced) {
            (Ok(a), Ok(b)) => {
                let bits = a.iter_padded().collect_bits();
                assert_eq!(b.iter_padded().collect_bits(), bits, "{jet}");
                assert_eq!(capture.outputs, [bits], "{jet}");
            }
            (Err(ExecutionError::JetFailed(_)), Err(ExecutionError::JetFailed(_))) => {
                assert!(capture.failed)
            }
            (a, b) => panic!("mismatched execution of {jet}: {a:?}, {b:?}"),
        }
    }
}

pub(crate) fn recycled_padding<E: JetEnvironment>(env: &E, jet: E::Jet) {
    for mask in [0, 0x5555_5555, u32::MAX] {
        let p = types::Context::with_context(|ctx| {
            let w = |n| N::const_word(&ctx, Word::u32(n));
            let discard = N::comp(&w(mask), &N::unit(&ctx)).unwrap();
            let parse = N::comp(&w(u32::MAX), &N::jet(&ctx, &jet)).unwrap();
            let copy = N::comp(&parse, &N::iden(&ctx)).unwrap();
            N::comp(&discard, &copy)
                .unwrap()
                .finalize_unpruned()
                .unwrap()
        });
        let zero = Value::zero(&p.arrow().target);
        let mut m = BitMachine::for_program(&p).unwrap();
        let mut cap = Capture::default();

        assert_eq!(m.exec(&p, env).unwrap(), zero);
        assert_eq!(m.exec_with_tracker(&p, env, &mut cap).unwrap(), zero);

        let padded = zero.iter_padded().collect_bits();
        assert_eq!(cap.inputs.last(), Some(&padded));
        assert!(cap.outputs.ends_with(&[padded.clone(), padded]));
        assert_eq!(
            m.exec_with_tracker(&p, env, &mut SetTracker::default())
                .unwrap(),
            zero
        );
    }
}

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

fn run_pair(program: &RedeemNode) -> Capture {
    let env = CoreEnv::new();
    let mut capture = Capture::default();

    let traced = BitMachine::for_program(program)
        .unwrap()
        .exec_with_tracker(program, &env, &mut capture)
        .unwrap();
    let direct = BitMachine::for_program(program)
        .unwrap()
        .exec(program, &env)
        .unwrap();

    assert_eq!(
        traced.iter_padded().collect_bits(),
        direct.iter_padded().collect_bits()
    );
    assert_eq!(traced, direct);
    capture
}

#[test]
fn core_callbacks_and_padding() {
    compare_catalog(&CoreEnv::new(), &Core::ALL);
    recycled_padding(&CoreEnv::new(), Core::ParseSequence);

    #[cfg(feature = "elements")]
    {
        let env = crate::jet::elements::ElementsEnv::dummy();
        compare_catalog(&env, &crate::jet::Elements::ALL);
        recycled_padding(&env, crate::jet::Elements::ParseSequence);
    }
}

#[test]
fn callback_frame_boundaries_and_unaligned_jets() {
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
        let id = N::iden(&ctx);
        ctx.unify(&id.arrow().source, &types::Type::two_two_n(&ctx, 0), "bit")
            .unwrap();
        id.finalize_unpruned().unwrap()
    });
    let mut m = BitMachine::for_program(&id).unwrap();
    m.input(&Value::u1(1)).unwrap();

    m.exec_with_tracker(&id, &CoreEnv::new(), &mut Bits)
        .unwrap();

    let p = types::Context::with_context(|ctx| {
        let w = |n| N::const_word(&ctx, Word::u32(n));
        let add = N::comp(
            &N::pair(&w(u32::MAX), &w(1)).unwrap(),
            &N::jet(&ctx, &Core::Add32),
        )
        .unwrap();
        N::injr(&add).finalize_unpruned().unwrap()
    });

    assert_eq!(
        run_pair(&p).outputs.last().unwrap(),
        &(vec![0x80, 0, 0, 0, 0], 33)
    );
}

#[test]
fn disconnect_c90920749040_bounds_and_frames() {
    let prog = hex::decode_to_vec("c90920749040").unwrap();
    let p =
        RedeemNode::decode::<_, _, Core>(BitIter::from(&prog[..]), BitIter::from(vec![])).unwrap();

    assert_eq!(
        p.ihr().to_string(),
        "85313720ee43ae0ee03f88b05e6d9e4494308c6897bdeb3e93b94559c3317484"
    );
    assert_eq!(p.to_vec_with_witness(), (prog, vec![]));

    let a = Arena::new::<Core>(&p, InternalSharing::default()).unwrap();
    let mut scratch = vec![admission::HIDDEN_BOUNDS; a.nodes.len()];
    let totals = admission::consensus_bounds_profile_into(
        simplicity_core::codec::Profile::Core(false),
        &a.types,
        &a.nodes,
        &a.roots,
        64,
        &mut scratch,
    )
    .unwrap();

    assert_eq!(totals.uwords, 13);
    assert!(run_pair(&p).inputs.iter().any(|(_, w)| *w == 256));
}

#[test]
fn tail_word_reports_no_output_frame() {
    let program = types::Context::with_context(|ctx| {
        let word = N::const_word(&ctx, Word::u8(0xa5));
        N::comp(&N::unit(&ctx), &word)
            .unwrap()
            .finalize_unpruned()
            .unwrap()
    });

    let capture = run_pair(&program);

    assert_eq!(capture.inputs.len(), 3);
    // Only the unit reports a successful output frame.
    assert_eq!(capture.outputs, [(vec![], 0)]);
}

#[test]
fn disconnect_reports_input_before_tail_move() {
    use std::cell::Cell;

    use crate::node::DisconnectConstructible;

    struct OneShot {
        request: Cell<bool>,
        inputs: Vec<(Vec<u8>, usize)>,
    }
    impl ExecTracker for OneShot {
        fn needs_frames(&self) -> bool {
            // Select tracing at dispatch, then decline ordinary frame snapshots.
            self.request.replace(false)
        }

        fn visit_node(&mut self, node: &RedeemNode, input: FrameIter, output: NodeOutput) {
            assert!(matches!(node.inner(), Inner::Disconnect(..)));
            assert!(matches!(output, NodeOutput::NonTerminal));
            self.inputs.push(input.collect_bits());
        }
    }

    let p = types::Context::with_context(|ctx| {
        let byte = N::const_word(&ctx, Word::u8(0x5a));
        let disc = N::disconnect(&N::iden(&ctx), &Some(N::unit(&ctx))).unwrap();
        N::comp(&byte, &disc).unwrap().finalize_unpruned().unwrap()
    });
    let mut tracker = OneShot {
        request: Cell::new(true),
        inputs: vec![],
    };

    BitMachine::for_program(&p)
        .unwrap()
        .exec_with_tracker(&p, &CoreEnv::new(), &mut tracker)
        .unwrap();

    assert_eq!(tracker.inputs, [(vec![0x5a], 8)]);
}

#[test]
fn failed_assertions_preserve_prior_visits() {
    let env = CoreEnv::new();

    for (right, same_hash) in [(false, false), (true, false), (false, true), (true, true)] {
        let p = types::Context::with_context(|ctx| {
            let u = N::unit(&ctx);
            let tag = if right { N::injr(&u) } else { N::injl(&u) };
            let input = N::pair(&tag, &u).unwrap();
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
            N::comp(&input, &N::pair(&case, &assertion).unwrap())
                .unwrap()
                .finalize_unpruned()
                .unwrap()
        });
        let Inner::Comp(_, both) = p.inner() else {
            unreachable!()
        };
        let Inner::Pair(case, assertion) = both.inner() else {
            unreachable!()
        };
        let mut tracker = SetTracker::default();

        let res = BitMachine::for_program(&p)
            .unwrap()
            .exec_with_tracker(&p, &env, &mut tracker);

        assert!(matches!(res, Err(ExecutionError::ReachedPrunedBranch(_))));
        let (case_id, assertion_id) = (case.ihr(), assertion.ihr());
        assert_eq!(
            (
                tracker.contains_left(case_id),
                tracker.contains_right(case_id),
                case_id == assertion_id
            ),
            (!right, right, same_hash)
        );
        assert_eq!(
            (
                tracker.contains_left(assertion_id),
                tracker.contains_right(assertion_id)
            ),
            (same_hash && !right, same_hash && right)
        );
    }
}

#[test]
fn trace_limits_and_overlapping_transfer() {
    let env = CoreEnv::new();
    let p = types::Context::with_context(|ctx| {
        let u = N::unit(&ctx);
        N::comp(&u, &u).unwrap().finalize_unpruned().unwrap()
    });
    let a = Arena::new::<Core>(&p, InternalSharing::default()).unwrap();
    let mut m = BitMachine::for_program(&p).unwrap();
    let base = trace::Limits::for_program(&p);
    let mut run = |cost, frames| {
        m.trace(
            &a,
            &Run::Core(&env),
            &mut Capture::default(),
            &mut [],
            trace::Limits {
                cost,
                frames,
                ..base
            },
        )
    };

    assert!(matches!(
        run(0, base.frames),
        Err(ExecutionError::LimitExceeded(LimitError::MaxStepsExceeded))
    ));
    assert!(matches!(
        run(base.cost, 2),
        Err(ExecutionError::LimitExceeded(LimitError::InvalidBounds))
    ));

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
