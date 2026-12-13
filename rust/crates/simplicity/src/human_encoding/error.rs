// SPDX-License-Identifier: MIT OR Apache-2.0

//! Diagnostics for human-readable Simplicity programs.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::{error, fmt};

use super::Position;
use crate::types;

/// Diagnostics grouped by source position.
#[derive(Clone, Debug, Default)]
pub struct ErrorSet {
    context: Option<Arc<str>>,
    errors: BTreeMap<Option<Position>, Vec<Error>>,
}

impl ErrorSet {
    /// Create an empty set.
    pub fn new() -> Self {
        Self::default()
    }

    /// Return the first error and its position, if known.
    pub fn first_error(&self) -> Option<(Option<Position>, &Error)> {
        let (&position, errors) = self.errors.first_key_value()?;
        Some((position, errors.first()?))
    }

    /// Iterate over errors in position order, starting with unlocated errors.
    pub fn iter(&self) -> impl Iterator<Item = &Error> {
        self.errors.values().flatten()
    }

    /// Create a set containing one error at the given position.
    pub fn single<P: Into<Position>, E: Into<Error>>(position: P, err: E) -> Self {
        let mut set = Self::new();
        set.add(position, err);
        set
    }

    /// Create a set containing one error without a source position.
    pub fn single_no_position<E: Into<Error>>(err: E) -> Self {
        let mut set = Self::new();
        set.add_no_position(err);
        set
    }

    /// Record an error at the given position.
    pub fn add<P: Into<Position>, E: Into<Error>>(&mut self, position: P, err: E) {
        self.errors
            .entry(Some(position.into()))
            .or_default()
            .push(err.into());
    }

    /// Record an error without a source position.
    pub fn add_no_position<E: Into<Error>>(&mut self, err: E) {
        self.errors.entry(None).or_default().push(err.into());
    }

    /// Merge diagnostics from the same source.
    pub fn merge(&mut self, other: &Self) {
        match (&self.context, &other.context) {
            (None, Some(b)) => self.context = Some(Arc::clone(b)),
            (Some(a), Some(b)) => {
                assert_eq!(a, b, "cannot merge error sets for different source input")
            }
            _ => {}
        }

        for (pos, errs) in &other.errors {
            self.errors.entry(*pos).or_default().extend_from_slice(errs);
        }
    }

    /// Attach the input so diagnostics can show the source line and column.
    pub fn add_context(&mut self, s: Arc<str>) {
        assert!(
            self.context.is_none(),
            "tried to add context to the same error context twice"
        );

        self.context = Some(s);
    }

    /// Returns whether the set is empty.
    pub fn is_empty(&self) -> bool {
        self.errors.is_empty()
    }

    /// Count distinct positions, grouping all unlocated errors together.
    pub fn len(&self) -> usize {
        self.errors.len()
    }

    /// Converts the error set into a result.
    pub fn into_result<T>(self, ok: T) -> Result<T, Self> {
        self.into_result_with(|| ok)
    }

    /// Compute the success value only if there are no errors.
    pub fn into_result_with<T, F: FnOnce() -> T>(self, okfn: F) -> Result<T, Self> {
        if self.is_empty() {
            Ok(okfn())
        } else {
            Err(self)
        }
    }
}

impl error::Error for ErrorSet {
    fn cause(&self) -> Option<&(dyn error::Error + 'static)> {
        match self.first_error()?.1 {
            Error::TypeCheck(e) => Some(e),
            _ => None,
        }
    }
}

impl fmt::Display for ErrorSet {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let lines = self
            .context
            .as_deref()
            .map(|src| src.split('\n').collect::<Vec<_>>());

        for (pos, errs) in &self.errors {
            for err in errs {
                match (pos, &lines) {
                    (None, _) => writeln!(f, "Error: {err}")?,
                    (Some(p), _) if p.line == 0 => writeln!(f, "end of input: {err}")?,
                    (Some(p), None) => writeln!(f, "{:4}:{:2}: {err}\n", p.line, p.column)?,
                    (Some(p), Some(lines)) => {
                        let line = lines.get(p.line - 1).copied().unwrap_or_default();
                        writeln!(
                            f,
                            "{:5} | {line}\n      | {:>w$}\n      \\-- {err}\n",
                            p.line,
                            "^",
                            w = p.column
                        )?;
                    }
                }
            }
        }

        Ok(())
    }
}

/// An individual error in the human-readable encoding.
#[derive(Clone, Debug)]
pub enum Error {
    /// The exponent in a `2^n` type is invalid.
    Bad2ExpNumber(u32),
    /// A constant word has an invalid bit length.
    BadWordLength { bit_length: usize },
    /// A `fail` node has fewer than 128 bits of entropy.
    EntropyInsufficient { bit_length: usize },
    /// A `fail` node has more than 512 bits of entropy.
    EntropyTooMuch { bit_length: usize },
    /// A hole remains outside a disconnect at commitment time.
    HoleAtCommitTime {
        name: Arc<str>,
        arrow_source: Arc<types::Incomplete>,
        arrow_target: Arc<types::Incomplete>,
    },
    /// A disconnect node had a non-hole child at commit time.
    HoleFilledAtCommitTime,
    /// The expression name is reserved.
    NameIllegal(Arc<str>),
    /// A type declaration has no matching expression.
    NameIncomplete(Arc<str>),
    /// A referenced expression is missing.
    NameMissing(Arc<str>),
    /// Several expressions share the same name.
    NameRepeated(Arc<str>),
    /// The program has no `main` expression.
    NoMain,
    /// Parsing failed.
    ParseFailed(Option<String>),
    /// Lexing failed.
    LexFailed(String),
    /// A number is out of range.
    NumberOutOfRange(String),
    /// Type checking failed.
    TypeCheck(types::Error),
    /// An expression refers to an undefined symbol.
    Undefined(String),
    /// The jet name is unknown.
    UnknownJet(String),
    /// A witness or disconnect node was accessible from multiple paths.
    WitnessDisconnectRepeated { name: Arc<str>, count: usize },
}

impl_from!(Error: types::Error => TypeCheck);

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        use Error::*;

        match self {
            BadWordLength { bit_length: n } => {
                write!(f, "word length {n} is not a valid power of 2")
            }
            Bad2ExpNumber(e) => write!(f, "types may be 2^n for n a power of 2, but not 2^{e}"),
            EntropyInsufficient { bit_length: n } => {
                write!(f, "fail node has insufficient entropy ({n} bits, need 128)")
            }
            EntropyTooMuch { bit_length: n } => {
                write!(f, "fail node has too much entropy ({n} bits, max 512)")
            }
            HoleAtCommitTime {
                name,
                arrow_source: src,
                arrow_target: tgt,
            } => {
                write!(
                    f,
                    "unfilled hole ?{name} at commitment time; type arrow {src} -> {tgt}"
                )
            }
            HoleFilledAtCommitTime => {
                f.write_str("disconnect node has a non-hole child at commit time")
            }
            NameIllegal(s) => write!(f, "name `{s}` is not allowed in this context"),
            NameIncomplete(s) => write!(f, "name `{s}` has no expression"),
            NameMissing(s) => write!(f, "name `{s}` is referred to but does not exist"),
            NameRepeated(s) => write!(f, "name `{s}` occured mulitple times"),
            NoMain => f.write_str("program does not define `main`"),
            NumberOutOfRange(n) => write!(f, "number {n} was out of allowable range"),
            ParseFailed(None) => f.write_str("could not parse"),
            ParseFailed(Some(raw)) => write!(f, "could not parse `{raw}`"),
            LexFailed(msg) => write!(f, "could not parse: {msg}"),
            TypeCheck(e) => fmt::Display::fmt(e, f),
            Undefined(s) => write!(f, "reference to undefined symbol `{s}`"),
            UnknownJet(s) => write!(f, "unknown jet `{s}`"),
            WitnessDisconnectRepeated { name, count } => {
                write!(
                    f,
                    "witness/disconnect node {name} was accessible by {count} distinct paths from the same root"
                )
            }
        }
    }
}
