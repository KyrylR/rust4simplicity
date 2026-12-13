// SPDX-License-Identifier: MIT OR Apache-2.0

//! Compare the callback path against execution by the core machine.
use super::*;
use crate::{
    BitCollector, BitIter, ConstructNode,
    jet::{Core, CoreEnv, Jet},
    node::{CoreConstructible, Inner},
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
        let run = || {
            let mut m = BitMachine::for_program(&p).unwrap();
            m.input(&input).unwrap();
            m
        };
        let mut cap = Capture::default();
        let (res, tr) = (
            run().exec(&p, env),
            run().exec_with_tracker(&p, env, &mut cap),
        );
        assert_eq!(cap.inputs, [input.iter_padded().collect_bits()], "{jet}");
        match (res, tr) {
            (Ok(a), Ok(b)) => {
                let bits = a.iter_padded().collect_bits();
                assert_eq!(
                    (b.iter_padded().collect_bits(), cap.outputs),
                    (bits.clone(), vec![bits]),
                    "{jet}"
                );
            }
            (Err(ExecutionError::JetFailed(_)), Err(ExecutionError::JetFailed(_))) => {
                assert!(cap.failed)
            }
            (a, b) => panic!("mismatched execution of {jet}: {a:?}, {b:?}"),
        }
    }
}

pub(crate) fn recycled_padding<E: JetEnvironment>(env: &E, jet: E::Jet) {
    type N<'a> = Arc<ConstructNode<'a>>;
    for mask in [0, 0x5555_5555, u32::MAX] {
        let p = types::Context::with_context(|ctx| {
            let w = |n| N::const_word(&ctx, crate::Word::u32(n));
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
        assert_eq!(
            cap.outputs.iter().rev().take(2).collect::<Vec<_>>(),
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

fn run_pair(p: &RedeemNode) -> Capture {
    let env = CoreEnv::new();
    let mut cap = Capture::default();
    let a = BitMachine::for_program(p)
        .unwrap()
        .exec_with_tracker(p, &env, &mut cap)
        .unwrap();
    let b = BitMachine::for_program(p).unwrap().exec(p, &env).unwrap();
    assert_eq!(
        a.iter_padded().collect_bits(),
        b.iter_padded().collect_bits()
    );
    assert_eq!(a, b);
    cap
}

#[test]
fn callback_frame_boundaries_and_unaligned_jets() {
    type N<'a> = Arc<ConstructNode<'a>>;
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
        let w = |n| N::const_word(&ctx, crate::Word::u32(n));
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
fn disconnect_reports_input_before_tail_move() {
    use crate::node::DisconnectConstructible;
    use std::cell::Cell;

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
        type N<'a> = Arc<ConstructNode<'a>>;
        let byte = N::const_word(&ctx, crate::Word::u8(0x5a));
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
    type N<'a> = Arc<ConstructNode<'a>>;
    let env = CoreEnv::new();
    for (right, same_hash) in [(false, false), (true, false), (false, true), (true, true)] {
        let p = types::Context::with_context(|ctx| {
            let u = N::unit(&ctx);
            let input = N::pair(&if right { N::injr(&u) } else { N::injl(&u) }, &u).unwrap();
            let (l, r) = (N::take(&u), N::drop_(&u));
            let case = if same_hash {
                N::case(&l, &r)
            } else {
                N::case(&N::unit(&ctx), &N::unit(&ctx))
            }
            .unwrap();
            let asst = if right {
                N::assertl(&l, r.cmr())
            } else {
                N::assertr(l.cmr(), &r)
            }
            .unwrap();
            N::comp(&input, &N::pair(&case, &asst).unwrap())
                .unwrap()
                .finalize_unpruned()
                .unwrap()
        });
        let Inner::Comp(_, both) = p.inner() else {
            unreachable!()
        };
        let Inner::Pair(case, asst) = both.inner() else {
            unreachable!()
        };
        let mut tr = SetTracker::default();
        let res = BitMachine::for_program(&p)
            .unwrap()
            .exec_with_tracker(&p, &env, &mut tr);
        assert!(matches!(res, Err(ExecutionError::ReachedPrunedBranch(_))));
        let (ci, ai) = (case.ihr(), asst.ihr());
        assert_eq!(
            (tr.contains_left(ci), tr.contains_right(ci), ci == ai),
            (!right, right, same_hash)
        );
        assert_eq!(
            (tr.contains_left(ai), tr.contains_right(ai)),
            (same_hash && !right, same_hash && right)
        );
    }
}

#[test]
fn trace_limits_and_overlapping_transfer() {
    type N<'a> = Arc<ConstructNode<'a>>;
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
