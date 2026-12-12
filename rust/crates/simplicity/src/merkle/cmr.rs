// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::Tmr;
use crate::value::Word;

use super::{impl_cmr_common, impl_mr_ops, impl_mr_type};

impl_mr_type! {
    /// Commitment Merkle root
    ///
    /// A Merkle root that commits to a node's combinator and recursively its children.
    ///
    /// Importantly, witness data and right disconnect branches are _not_ included in the hash.
    /// This makes these elements malleable while preserving program identity (SegWit, delegation).
    ///
    /// Uniquely identifies a program's structure in terms of combinators at commitment time.
    pub struct Cmr([u8; 32]) from [Tmr];
}

impl_cmr_common!(Cmr);

impl Cmr {
    impl_mr_ops!(iv: witness => CMR_WITNESS_IV);
    impl_mr_ops!(un: disconnect => cmr_disconnect);

    pub fn const_word(word: &Word) -> Self {
        use crate::BitCollector;
        let (bytes, _) = word.as_value().iter_padded().collect_bits();
        Self(simplicity_core::codec::word_cmr(word.n() as u32, &bytes, 0).expect("valid word"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::node::{ConstructNode, CoreConstructible};
    use crate::types;
    use simplicity_core::merkle as roots;
    use std::str::FromStr;
    use std::sync::Arc;

    #[test]
    fn cmr_vectors_and_ivs() {
        types::Context::with_context(|ctx| {
            let unit = Arc::<ConstructNode>::unit(&ctx);
            let want = "c40a10263f7436b4160acbef1c36fba4be4d95df181a968afeab5eac247adff7";
            assert_eq!(unit.cmr().to_string(), want);
            assert_eq!(format!("{:.8}", unit.cmr()), "c40a1026");
            assert_eq!(Cmr::from_str(want), Ok(unit.cmr()));
            assert_eq!(
                Cmr::const_word(&Word::u1(0)),
                Cmr::from_str("a51cfd799d0bc368f48208032fc3881953f35aa7fd2b985cb237cbad143e30d2")
                    .unwrap(),
            );
            for (node, hex) in [
                (
                    Arc::<ConstructNode>::injl(&unit),
                    "8881aff5160cc0c9f8ecead8b401fa97eef5fc60752e98d247561a4da6ce965e",
                ),
                (
                    Arc::<ConstructNode>::injr(&unit),
                    "a0438b723648727b3f2d185fcd9569e022a4478eb25fdfa538eac59d817c311c",
                ),
            ] {
                assert_eq!(node.cmr().to_string(), hex);
                assert_eq!(Cmr::from_str(hex).unwrap(), node.cmr());
            }
        });
        super::super::check_ivs(
            "Commitment\x1f",
            &[
                (roots::CMR_UNIT_IV, "unit"),
                (roots::CMR_IDEN_IV, "iden"),
                (roots::CMR_INJL_IV, "injl"),
                (roots::CMR_INJR_IV, "injr"),
                (roots::CMR_TAKE_IV, "take"),
                (roots::CMR_DROP_IV, "drop"),
                (roots::CMR_COMP_IV, "comp"),
                (roots::CMR_CASE_IV, "case"),
                (roots::CMR_PAIR_IV, "pair"),
                (roots::CMR_DISCONNECT_IV, "disconnect"),
                (roots::CMR_WITNESS_IV, "witness"),
                (roots::CMR_FAIL_IV, "fail"),
            ],
        );
        super::super::check_ivs("", &[(roots::IDENTITY_IV, "Identity")]);
    }
}
