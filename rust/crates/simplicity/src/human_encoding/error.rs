// SPDX-License-Identifier: MIT OR Apache-2.0

//! Parsing Errors

use std::collections::BTreeMap;
use std::sync::Arc;
use std::{error, fmt};

use crate::types;

use super::Position;

/// A set of errors found in a human-readable encoding of a Simplicity program.
#[derive(Clone, Debug, Default)]
pub struct ErrorSet {
    context: Option<Arc<str>>,
    errors: BTreeMap<Option<Position>, Vec<Error>>,
}

impl ErrorSet {
    /// Constructs a new empty error set.
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns the first (and presumably most important) error in the set, if it
    /// is non-empty, along with its position.
    pub fn first_error(&self) -> Option<(Option<Position>, &Error)> {
        self.errors.iter().next().map(|(a, b)| (*a, &b[0]))
    }

    /// Return an iterator over the errors in the error set.
    pub fn iter(&self) -> impl Iterator<Item = &Error> {
        self.errors.values().flatten()
    }

    /// Constructs a new error set with a single error in it.
    pub fn single<P: Into<Position>, E: Into<Error>>(position: P, err: E) -> Self {
        let mut set = Self::new();
        set.add(position, err);
        set
    }

    /// Constructs a new error set with a single error in it.
    pub fn single_no_position<E: Into<Error>>(err: E) -> Self {
        let mut set = Self::new();
        set.add_no_position(err);
        set
    }

    /// Adds an error to the error set.
    pub fn add<P: Into<Position>, E: Into<Error>>(&mut self, position: P, err: E) {
        self.errors
            .entry(Some(position.into()))
            .or_default()
            .push(err.into());
    }

    /// Adds an error to the error set.
    pub fn add_no_position<E: Into<Error>>(&mut self, err: E) {
        self.errors.entry(None).or_default().push(err.into());
    }

    /// Merges another set of errors into the current set.
    ///
    /// # Panics
    ///
    /// Panics if the two sets have different contexts attached.
    pub fn merge(&mut self, other: &Self) {
        match (&self.context, &other.context) {
            (None, Some(b)) => self.context = Some(Arc::clone(b)),
            (Some(a), Some(b)) => {
                assert_eq!(a, b, "cannot merge error sets for different source input");
            }
            _ => {}
        }
        for (pos, errs) in &other.errors {
            self.errors
                .entry(*pos)
                .or_default()
                .extend(errs.iter().cloned());
        }
    }

    /// Attaches the input code to the error set, so that error messages can include
    /// line numbers etc.
    ///
    /// # Panics
    ///
    /// Panics if it is called twice on the same error set. You should call this once
    /// with the complete input code.
    pub fn add_context(&mut self, s: Arc<str>) {
        assert!(
            self.context.is_none(),
            "tried to add context to the same error context twice"
        );
        self.context = Some(s);
    }

    /// Returns a boolean indicating whether the set is empty.
    pub fn is_empty(&self) -> bool {
        self.errors.is_empty()
    }

    /// Returns the number of errors currently in the set.
    pub fn len(&self) -> usize {
        self.errors.len()
    }

    /// Converts the error set into a result.
    ///
    /// If the set is empty, returns Ok with the given value. Otherwise
    /// returns Err with itself.
    pub fn into_result<T>(self, ok: T) -> Result<T, Self> {
        self.into_result_with(|| ok)
    }

    /// Converts the error set into a result.
    ///
    /// If the set is empty, returns Ok with the result of calling the given closure.
    /// Otherwise returns Err with itself.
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
        let lines: Vec<_> = self
            .context
            .as_deref()
            .into_iter()
            .flat_map(|s| s.split('\n'))
            .collect();

        for (pos, errs) in &self.errors {
            for err in errs {
                match (pos, self.context.as_deref()) {
                    (Some(pos), Some(_)) if pos.line != 0 => {
                        let line = lines.get(pos.line - 1).copied().unwrap_or_default();
                        writeln!(
                            f,
                            "{:5} | {line}\n      | {:>w$}\n      \\-- {err}\n",
                            pos.line,
                            "^",
                            w = pos.column,
                        )?;
                    }
                    (Some(pos), _) if pos.line == 0 => writeln!(f, "end of input: {err}")?,
                    (Some(pos), _) => writeln!(f, "{:4}:{:2}: {err}\n", pos.line, pos.column)?,
                    (None, _) => writeln!(f, "Error: {err}")?,
                }
            }
        }
        Ok(())
    }
}

/// An individual error.
///
/// Generally this structure should not be used on its own, but only wrapped in an
/// [`ErrorSet`]. This is because in the human-readable encoding errors it is usually
/// possible to continue past individual errors, and the user would prefer to see as
/// many as possible at once.
#[derive(Clone, Debug)]
pub enum Error {
    /// A number of the form 2^y was used as a type but y was not an allowed value
    Bad2ExpNumber(u32),
    /// A constant word had a length which was not an allowable power of 2
    BadWordLength { bit_length: usize },
    /// A "fail" node was provided with less than 128 bits of entropy
    EntropyInsufficient { bit_length: usize },
    /// A "fail" node was provided with more than 512 bits of entropy
    EntropyTooMuch { bit_length: usize },
    /// When converting to a `CommitNode`, there were unfilled holes which prevent
    /// us from knowing the whole program.
    HoleAtCommitTime {
        name: Arc<str>,
        arrow_source: Arc<types::Incomplete>,
        arrow_target: Arc<types::Incomplete>,
    },
    /// When converting to a `CommitNode`, a disconnect node had an actual node rather
    /// than a hole.
    HoleFilledAtCommitTime,
    /// An expression name was not allowed to be used as a name.
    NameIllegal(Arc<str>),
    /// An expression was given a type, but no actual expression was provided.
    NameIncomplete(Arc<str>),
    /// An expression was referenced but did not refer to anything.
    NameMissing(Arc<str>),
    /// An expression name was used for multiple expressions.
    NameRepeated(Arc<str>),
    /// Program did not have a `main` expression
    NoMain,
    /// Parsing failed; the string (if any) is a description of the token at which
    /// parsing failed.
    ParseFailed(Option<String>),
    /// Lexing failed
    LexFailed(String),
    /// A number was parsed in some context but was out of range.
    NumberOutOfRange(String),
    /// Simplicity type-checking error
    TypeCheck(types::Error),
    /// Expression referred to an undefined symbol
    Undefined(String),
    /// A given jet is not a known jet
    UnknownJet(String),
    /// A witness or disconnect node was accessible from multiple paths.
    WitnessDisconnectRepeated { name: Arc<str>, count: usize },
}

impl From<types::Error> for Error {
    fn from(e: types::Error) -> Self {
        Error::TypeCheck(e)
    }
}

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
            } => write!(
                f,
                "unfilled hole ?{name} at commitment time; type arrow {src} -> {tgt}"
            ),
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
            WitnessDisconnectRepeated { name, count } => write!(
                f,
                "witness/disconnect node {name} was accessible by {count} distinct paths from the same root",
            ),
        }
    }
}
