// SPDX-License-Identifier: MIT OR Apache-2.0

//! Simplicity jets, their wire encodings and their execution environments.

#[cfg(feature = "bitcoin")]
#[macro_use]
mod transaction;
#[cfg(feature = "bitcoin")]
pub mod bitcoin;
#[cfg(feature = "elements")]
pub mod elements;
mod init;
pub mod type_name;

pub mod core {
    use super::init::core::Core;
    use super::{JetEnvironment, JetFailed, Run};

    /// The Core jets require no transaction data.
    #[derive(Default, Debug)]
    pub struct CoreEnv {
        _inner: (),
    }

    impl CoreEnv {
        pub fn new() -> Self {
            Self::default()
        }
    }

    impl JetEnvironment for CoreEnv {
        type Jet = Core;
    }

    impl super::Environment for CoreEnv {
        fn with_run<R>(&self, f: impl FnOnce(Run<'_>) -> R) -> Result<R, JetFailed> {
            Ok(f(Run::Core(self)))
        }
    }
}

use std::any::{Any, TypeId};
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::io::Write;

use simplicity_core::codec::{self, Profile};

use self::type_name::TypeName;
use crate::analysis::Cost;
use crate::{BitIter, BitWriter, Cmr, decode};

#[cfg(feature = "bitcoin")]
pub use self::bitcoin::{BitcoinEnv, BitcoinTxEnvView};
pub use self::core::CoreEnv;
#[cfg(feature = "elements")]
pub use self::elements::{ElementsTxEnv, ElementsTxEnvView};
#[cfg(feature = "bitcoin")]
pub use self::init::bitcoin::Bitcoin;
pub use self::init::core::Core;
#[cfg(feature = "elements")]
pub use self::init::elements::Elements;

/// A jet failed during execution.
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Hash)]
pub struct JetFailed;

impl std::fmt::Display for JetFailed {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("Jet failed during execution")
    }
}

impl std::error::Error for JetFailed {}

/// Family of jets that share an encoding scheme and execution environment.
pub trait Jet: DynJet + std::fmt::Debug + std::fmt::Display + Send + Sync + 'static {
    /// Return the CMR of the jet.
    fn cmr(&self) -> Cmr;
    /// Return the source type of the jet.
    fn source_ty(&self) -> TypeName;
    /// Return the target type of the jet.
    fn target_ty(&self) -> TypeName;
    /// Encode the jet to bits.
    fn encode(&self, w: &mut BitWriter<&mut dyn Write>) -> std::io::Result<usize>;
    /// Decode a jet from bits.
    fn decode<I: Iterator<Item = u8>>(bits: &mut BitIter<I>) -> Result<Self, decode::Error>
    where
        Self: Sized;
    /// Return the cost of the jet.
    fn cost(&self) -> Cost;
    /// Parse a jet from a string.
    fn parse(s: &str) -> Result<Self, crate::Error>
    where
        Self: Sized;
}

/// Lets `Box<dyn Jet>` work with `Clone`, `Eq`, `Ord`, and `Hash`.
pub trait DynJet {
    fn as_any(&self) -> &dyn Any;
    fn dyn_clone(&self) -> Box<dyn Jet>;
    fn dyn_eq(&self, other: &dyn Jet) -> bool;
    fn dyn_cmp(&self, other: &dyn Jet) -> Ordering;
    fn dyn_hash(&self, state: &mut dyn Hasher);
}

impl<T: Jet + Clone + Ord + Hash> DynJet for T {
    fn as_any(&self) -> &dyn Any {
        self
    }

    fn dyn_clone(&self) -> Box<dyn Jet> {
        Box::new(self.clone())
    }

    fn dyn_eq(&self, other: &dyn Jet) -> bool {
        other.as_any().downcast_ref::<Self>() == Some(self)
    }

    fn dyn_cmp(&self, other: &dyn Jet) -> Ordering {
        let other = other.as_any();
        match other.downcast_ref::<Self>() {
            Some(other) => self.cmp(other),
            None => TypeId::of::<Self>().cmp(&other.type_id()),
        }
    }

    fn dyn_hash(&self, mut state: &mut dyn Hasher) {
        self.hash(&mut state)
    }
}

impl Clone for Box<dyn Jet> {
    fn clone(&self) -> Self {
        (**self).dyn_clone()
    }
}

impl_ord_by!(
    Box<dyn Jet>,
    |a, b| eq: (**a).dyn_eq(&**b),
    cmp: (**a).dyn_cmp(&**b),
    hash: |s, h| (**s).dyn_hash(h)
);

/// A safe environment for a family of jets.
#[allow(private_bounds)]
pub trait JetEnvironment: Environment {
    /// Jet family supported by this environment.
    type Jet: Jet;
}

pub(crate) trait Environment {
    fn with_run<R>(&self, f: impl FnOnce(Run<'_>) -> R) -> Result<R, JetFailed>;
}

/// The prepared jet context for one evaluation.
pub(crate) enum Run<'a> {
    Core(&'a CoreEnv),
    #[cfg(feature = "bitcoin")]
    Bitcoin(&'a simplicity_core::jets::bitcoin::BitcoinRun<'a>),
    #[cfg(feature = "elements")]
    Elements(&'a simplicity_core::jets::elements::ElementsRun<'a>),
}

impl Run<'_> {
    pub(crate) fn exec(&self, id: u32, cells: &mut [u8], r: u32, w: u32) -> Result<u32, JetFailed> {
        use simplicity_core::jets;

        match self {
            Self::Core(_env) => jets::core::exec_core_jet(id, cells, r, w),
            #[cfg(feature = "bitcoin")]
            Self::Bitcoin(run) => jets::bitcoin::exec_bitcoin_jet(id, cells, r, w, run),
            #[cfg(feature = "elements")]
            Self::Elements(run) => jets::elements::exec_elements_jet(id, cells, r, w, run),
        }
        .map_err(|_| JetFailed)
    }
}

pub(crate) fn profile<J: Jet>() -> Profile {
    let _family = TypeId::of::<J>();

    #[cfg(feature = "bitcoin")]
    if _family == TypeId::of::<Bitcoin>() {
        return Profile::Bitcoin;
    }

    #[cfg(feature = "elements")]
    if _family == TypeId::of::<Elements>() {
        return Profile::Elements;
    }

    Profile::Core(false)
}

pub(crate) fn identify(jet: &dyn Jet) -> Result<(Profile, u32), JetFailed> {
    let any = jet.as_any();

    if let Some(j) = any.downcast_ref::<Core>() {
        return Ok((Profile::Core(false), j.index()));
    }

    #[cfg(feature = "bitcoin")]
    if let Some(j) = any.downcast_ref::<Bitcoin>() {
        return Ok((Profile::Bitcoin, j.index()));
    }

    #[cfg(feature = "elements")]
    if let Some(j) = any.downcast_ref::<Elements>() {
        return Ok((Profile::Elements, j.index()));
    }

    Err(JetFailed)
}

pub(crate) fn by_id<J: Jet>(id: u32) -> Result<Box<dyn Jet>, decode::Error> {
    Ok(match profile::<J>() {
        #[cfg(feature = "bitcoin")]
        Profile::Bitcoin => Box::new(Bitcoin::by_id(id)?),
        #[cfg(feature = "elements")]
        Profile::Elements => Box::new(Elements::by_id(id)?),
        _ => Box::new(Core::by_id(id)?),
    })
}

fn encode_code<J: Jet>(id: u32, w: &mut BitWriter<&mut dyn Write>) -> std::io::Result<usize> {
    let mut bytes = [0; 8];
    let mut cursor = codec::BitWriter::new(0);

    match profile::<J>() {
        Profile::Core(z) => codec::encode_core_jet_code(&mut cursor, &mut bytes, z, id),
        Profile::Bitcoin => codec::encode_bitcoin_jet_code(&mut cursor, &mut bytes, id),
        Profile::Elements => codec::encode_elements_jet_code(&mut cursor, &mut bytes, id),
    }
    .expect("catalog jet");

    w.write_bits_be(
        u64::from_be_bytes(bytes) >> (64 - cursor.pos),
        cursor.pos as usize,
    )
}

fn read_code<J: Jet>(bits: &mut BitIter<impl Iterator<Item = u8>>) -> Result<u32, decode::Error> {
    bits.read_code(|r, b| match profile::<J>() {
        Profile::Core(z) => codec::decode_core_jet_code(r, b, z),
        Profile::Bitcoin => codec::decode_bitcoin_jet_code(r, b),
        Profile::Elements => codec::decode_elements_jet_code(r, b),
    })
    .map_err(|e| match e {
        codec::CodecError::Eof => decode::Error::EndOfStream,
        _ => decode::Error::InvalidJet,
    })
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::{Core, CoreEnv};
    use crate::node::{ConstructNode, CoreConstructible as _};
    use crate::value::Word;
    use crate::{BitMachine, Value, types};

    #[test]
    fn core_jet_execution() {
        type N<'b> = Arc<ConstructNode<'b>>;

        types::Context::with_context(|ctx| {
            let two = N::const_word(&ctx, Word::u32(2));
            let inputs = N::pair(&two, &N::const_word(&ctx, Word::u32(16))).unwrap();
            let add = N::comp(&inputs, &N::jet(&ctx, &Core::Add32)).unwrap();
            assert_eq!(
                BitMachine::test_exec(add, &CoreEnv::new()).unwrap(),
                Value::product(Value::u1(0), Value::u32(18))
            );

            let pair = N::pair(&two, &N::const_word(&ctx, Word::u16(16))).unwrap();
            assert_eq!(
                BitMachine::test_exec(pair, &CoreEnv::new()).unwrap(),
                Value::product(Value::u32(2), Value::u16(16))
            );
        });
    }
}
