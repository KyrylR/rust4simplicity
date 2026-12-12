// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::jet::{Bitcoin, Jet};

/// SHA256 over sorted (name, raw CMR, decimal milliweight) records from
/// bitcoin/primitiveJetNode.inc at the pinned reference revision.
#[test]
fn generated_tables_match_primitive_jet_node_inc() {
    let mut jets = Bitcoin::ALL;
    jets.sort_by_cached_key(ToString::to_string);
    let mut records = Vec::new();
    for jet in jets {
        records.extend(jet.to_string().bytes());
        records.extend(jet.cmr().to_byte_array());
        records.extend(jet.cost().to_string().bytes());
    }
    assert_eq!(
        simplicity_core::sha256::hash_bytes(&records),
        [
            56, 133, 74, 55, 6, 43, 61, 115, 191, 0, 132, 191, 100, 216, 82, 54, 198, 79, 170, 37,
            220, 182, 11, 105, 165, 66, 36, 182, 72, 101, 19, 182
        ]
    );
}
