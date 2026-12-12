// SPDX-License-Identifier: MIT OR Apache-2.0

//! Type Arrows

use std::fmt;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::jet::Jet;
use crate::node::{DisconnectConstructible, NoDisconnect};
use crate::types::{Context, Error, Final, Type};
use crate::value::Word;

fn free<'brand>(ctx: &Context<'brand>, prefix: &str) -> Type<'brand> {
    static NEXT_ID: AtomicUsize = AtomicUsize::new(1);
    Type::free(
        ctx,
        format!("{prefix}{:02}", NEXT_ID.fetch_add(1, Ordering::SeqCst)),
    )
}

/// A container for an expression's source and target types, whether or not
/// these types are complete.
#[derive(Clone, Debug)]
pub struct Arrow<'brand> {
    /// The source type
    pub source: Type<'brand>,
    /// The target type
    pub target: Type<'brand>,
    /// Type inference context for both types.
    pub inference_context: Context<'brand>,
}

impl fmt::Display for Arrow<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} → {}", self.source, self.target)
    }
}

/// A container for the type data associated with an expression's source and
/// target types, if both types are complete.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct FinalArrow {
    /// The source type
    pub source: Arc<Final>,
    /// The target type
    pub target: Arc<Final>,
}

impl fmt::Display for FinalArrow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} → {}", self.source, self.target)
    }
}

impl FinalArrow {
    /// Same as [`Self::clone`] but named to make it clearer that this is cheap
    pub fn shallow_clone(&self) -> Self {
        self.clone()
    }
}

impl<'brand> Arrow<'brand> {
    fn new(ctx: &Context<'brand>, source: Type<'brand>, target: Type<'brand>) -> Self {
        Self {
            source,
            target,
            inference_context: ctx.clone(),
        }
    }

    fn free_pair(ctx: &Context<'brand>, src: &str, tgt: &str) -> Self {
        Self::new(ctx, free(ctx, src), free(ctx, tgt))
    }

    /// Finalize the source and target types in the arrow
    pub fn finalize(&self) -> Result<FinalArrow, Error> {
        Ok(FinalArrow {
            source: self.source.finalize()?,
            target: self.target.finalize()?,
        })
    }

    /// Same as [`Self::clone`] but named to make it clearer that this is cheap
    pub fn shallow_clone(&self) -> Self {
        self.clone()
    }

    fn for_case(left: Option<&Self>, right: Option<&Self>) -> Result<Self, Error> {
        if let (Some(l), Some(r)) = (left, right) {
            l.inference_context.check_eq(&r.inference_context)?;
        }
        let ctx = match (left, right) {
            (Some(l), _) => &l.inference_context,
            (_, Some(r)) => &r.inference_context,
            (None, None) => panic!("called `for_case` with no children"),
        };
        let (a, b, c) = (
            free(ctx, "case_a_"),
            free(ctx, "case_b_"),
            free(ctx, "case_c_"),
        );
        let source = Type::product(ctx, Type::sum(ctx, a.clone(), b.clone()), c.clone());
        let target = Type::free(ctx, String::new());
        if let Some(l) = left {
            ctx.bind_product(&l.source, &a, &c, "case combinator: left source = A × C")?;
            ctx.unify(&target, &l.target, "").unwrap();
        }
        if let Some(r) = right {
            ctx.bind_product(&r.source, &b, &c, "case combinator: left source = B × C")?;
            ctx.unify(
                &target,
                &r.target,
                "case combinator: left target = right target",
            )?;
        }
        Ok(Self::new(ctx, source, target))
    }

    fn for_disconnect(left: &Self, right: &Self) -> Result<Self, Error> {
        let ctx = &left.inference_context;
        ctx.check_eq(&right.inference_context)?;
        let (a, b) = (free(ctx, "disconnect_a_"), free(ctx, "disconnect_b_"));
        ctx.bind_product(
            &left.source,
            &Type::two_two_n(ctx, 8),
            &a,
            "disconnect combinator: left source = 2^256 × A",
        )?;
        ctx.bind_product(
            &left.target,
            &b,
            &right.source,
            "disconnect combinator: left target = B × C",
        )?;
        Ok(Self::new(
            ctx,
            a,
            Type::product(ctx, b, right.target.clone()),
        ))
    }

    /// A type arrow where both source and target types are new free variables.
    pub fn hidden(ctx: &Context<'brand>) -> Self {
        Self::free_pair(ctx, "hidden_src_", "hidden_tgt_")
    }

    /// A type arrow where both source and target types are fixed to unit.
    pub fn program(ctx: &Context<'brand>) -> Self {
        Self::new(ctx, Type::unit(ctx), Type::unit(ctx))
    }

    pub fn iden(ctx: &Context<'brand>) -> Self {
        let ty = free(ctx, "iden_src_");
        Self::new(ctx, ty.clone(), ty)
    }

    pub fn unit(ctx: &Context<'brand>) -> Self {
        Self::new(ctx, free(ctx, "unit_src_"), Type::unit(ctx))
    }

    pub fn injl(c: &Self) -> Self {
        let ctx = &c.inference_context;
        Self::new(
            ctx,
            c.source.clone(),
            Type::sum(ctx, c.target.clone(), free(ctx, "injl_tgt_")),
        )
    }
    pub fn injr(c: &Self) -> Self {
        let ctx = &c.inference_context;
        Self::new(
            ctx,
            c.source.clone(),
            Type::sum(ctx, free(ctx, "injr_tgt_"), c.target.clone()),
        )
    }
    pub fn take(c: &Self) -> Self {
        let ctx = &c.inference_context;
        Self::new(
            ctx,
            Type::product(ctx, c.source.clone(), free(ctx, "take_src_")),
            c.target.clone(),
        )
    }
    pub fn drop_(c: &Self) -> Self {
        let ctx = &c.inference_context;
        Self::new(
            ctx,
            Type::product(ctx, free(ctx, "drop_src_"), c.source.clone()),
            c.target.clone(),
        )
    }

    pub fn comp(l: &Self, r: &Self) -> Result<Self, Error> {
        let ctx = &l.inference_context;
        ctx.check_eq(&r.inference_context)?;
        ctx.unify(
            &l.target,
            &r.source,
            "comp combinator: left target = right source",
        )?;
        Ok(Self::new(ctx, l.source.clone(), r.target.clone()))
    }

    pub fn case(left: &Self, right: &Self) -> Result<Self, Error> {
        Self::for_case(Some(left), Some(right))
    }

    pub fn assertl(left: &Self) -> Result<Self, Error> {
        Self::for_case(Some(left), None)
    }

    pub fn assertr(right: &Self) -> Result<Self, Error> {
        Self::for_case(None, Some(right))
    }

    pub fn pair(l: &Self, r: &Self) -> Result<Self, Error> {
        let ctx = &l.inference_context;
        ctx.check_eq(&r.inference_context)?;
        ctx.unify(
            &l.source,
            &r.source,
            "pair combinator: left source = right source",
        )?;
        let tgt = Type::product(ctx, l.target.clone(), r.target.clone());
        Ok(Self::new(ctx, l.source.clone(), tgt))
    }

    pub fn fail(ctx: &Context<'brand>) -> Self {
        Self::free_pair(ctx, "fail_src_", "fail_tgt_")
    }

    pub fn const_word(ctx: &Context<'brand>, word: &Word) -> Self {
        Self::new(ctx, Type::unit(ctx), Type::two_two_n(ctx, word.n()))
    }

    pub fn jet(ctx: &Context<'brand>, jet: &dyn Jet) -> Self {
        ctx.check_jet(jet);
        Self::new(
            ctx,
            jet.source_ty().to_type(ctx),
            jet.target_ty().to_type(ctx),
        )
    }

    pub fn witness(ctx: &Context<'brand>) -> Self {
        Self::free_pair(ctx, "witness_src_", "witness_tgt_")
    }

    pub fn inference_context(&self) -> &Context<'brand> {
        &self.inference_context
    }
}

impl<'brand> DisconnectConstructible<'brand, Self> for Arrow<'brand> {
    fn disconnect(left: &Self, right: &Self) -> Result<Self, Error> {
        Self::for_disconnect(left, right)
    }
}

impl<'brand> DisconnectConstructible<'brand, NoDisconnect> for Arrow<'brand> {
    fn disconnect(left: &Self, _: &NoDisconnect) -> Result<Self, Error> {
        let ctx = &left.inference_context;
        let rhs = Self::new(
            ctx,
            Type::free(ctx, "disc_src".into()),
            Type::free(ctx, "disc_tgt".into()),
        );
        Self::for_disconnect(left, &rhs)
    }
}

impl<'brand> DisconnectConstructible<'brand, Option<&Self>> for Arrow<'brand> {
    fn disconnect(left: &Self, right: &Option<&Self>) -> Result<Self, Error> {
        match *right {
            Some(right) => Self::disconnect(left, right),
            None => Self::disconnect(left, &NoDisconnect),
        }
    }
}
