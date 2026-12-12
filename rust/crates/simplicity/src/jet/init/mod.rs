// SPDX-License-Identifier: MIT OR Apache-2.0

//! Public names are ordered as in rust-simplicity. Stable engine indices,
//! commitments, prices, and inferred arrows come directly from `simplicity-core`.

macro_rules! family {
    ($mod:ident, $name:ident, $count:ident, $roots:ident, $prices:ident, $file:literal $(, $ext:ident)?) => {
        pub mod $mod {
            use crate::jet::{Jet, TypeName};
            use crate::{BitIter, BitWriter, Cmr, Cost, decode};
            use simplicity_core::jets::core::*;
            $(use simplicity_core::jets::$ext::*;)?
            use std::{fmt, io, str};

            include!(concat!(env!("OUT_DIR"), "/", $file));

            const BY_ID: [$name; $count] = {
                let mut map = [$name::ALL[0]; $count];
                let mut seen = [false; $count];
                let mut i = 0;
                while i < $count {
                    let id = IDS[i] as usize;
                    assert!(!seen[id], "duplicate jet id");
                    seen[id] = true;
                    map[id] = $name::ALL[i];
                    i += 1;
                }
                map
            };

            impl $name {
                pub(crate) const fn index(self) -> u32 {
                    IDS[self as usize]
                }
                pub(crate) fn by_id(id: u32) -> Result<Self, decode::Error> {
                    BY_ID.get(id as usize).copied().ok_or(decode::Error::InvalidJet)
                }
            }

            impl Jet for $name {
                fn cmr(&self) -> Cmr {
                    Cmr::from_byte_array($roots[self.index() as usize])
                }
                fn cost(&self) -> Cost {
                    Cost::from_milliweight($prices[self.index() as usize])
                }
                fn source_ty(&self) -> TypeName {
                    TypeName(ARROWS[self.index() as usize].0)
                }
                fn target_ty(&self) -> TypeName {
                    TypeName(ARROWS[self.index() as usize].1)
                }
                fn encode(&self, w: &mut BitWriter<&mut dyn io::Write>) -> io::Result<usize> {
                    crate::jet::encode_code(crate::jet::profile::<Self>(), self.index(), w)
                }
                fn decode<I: Iterator<Item = u8>>(bits: &mut BitIter<I>) -> Result<Self, decode::Error> {
                    Self::by_id(crate::jet::read_code(crate::jet::profile::<Self>(), bits)?)
                }
                fn parse(s: &str) -> Result<Self, crate::Error> {
                    s.parse()
                }
            }

            impl fmt::Display for $name {
                fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
                    f.write_str(NAMES[*self as usize])
                }
            }

            impl str::FromStr for $name {
                type Err = crate::Error;
                fn from_str(s: &str) -> Result<Self, Self::Err> {
                    NAMES
                        .binary_search(&s)
                        .map(|i| Self::ALL[i])
                        .map_err(|_| crate::Error::InvalidJetName(s.to_owned()))
                }
            }

            #[cfg(test)]
            #[test]
            fn catalog_roundtrip() {
                for jet in $name::ALL {
                    let mut bytes = Vec::new();
                    let mut w = BitWriter::new(&mut bytes as &mut dyn io::Write);
                    jet.encode(&mut w).unwrap();
                    w.flush_all().unwrap();
                    assert_eq!(jet, $name::decode(&mut BitIter::from(bytes)).unwrap());
                    assert_eq!(jet, jet.to_string().parse().unwrap());
                }
            }
        }
    };
}

family!(
    core,
    Core,
    CORE_JET_COUNT,
    CORE_JET_CMRS,
    CORE_JET_COSTS,
    "core_jets.rs"
);
#[cfg(feature = "bitcoin")]
family!(
    bitcoin,
    Bitcoin,
    BITCOIN_JET_COUNT,
    BITCOIN_JET_CMRS,
    BITCOIN_JET_COSTS,
    "bitcoin_jets.rs",
    bitcoin
);
#[cfg(feature = "elements")]
family!(
    elements,
    Elements,
    ELEMENTS_JET_COUNT,
    ELEMENTS_JET_CMRS,
    ELEMENTS_JET_COSTS,
    "elements_jets.rs",
    elements
);
