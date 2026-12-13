// SPDX-License-Identifier: MIT OR Apache-2.0

/// Follow a binary decision tree to decode a jet from an iterator of bits.
///
/// An empty branch rejects the code and a leaf returns the named jet.
#[macro_export]
macro_rules! decode_bits {
    ($bits:ident, {}) => {
        Err($crate::decode::Error::InvalidJet.into())
    };
    ($bits:ident, {$jet:path}) => {
        Ok($jet)
    };
    ($bits:ident, { 0 => $false_branch:tt, 1 => $true_branch:tt }) => {
        match $bits.next() {
            None => Err($crate::decode::Error::EndOfStream.into()),
            Some(false) => $crate::decode_bits!($bits, $false_branch),
            Some(true) => $crate::decode_bits!($bits, $true_branch),
        }
    };
}

/// Serialize with [`std::fmt::Display`] and deserialize with [`std::str::FromStr`].
#[macro_export]
macro_rules! impl_serde_string {
    ($name:ident) => {
        #[cfg(feature = "serde")]
        impl serde::Serialize for $name {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                serializer.collect_str(self)
            }
        }

        #[cfg(feature = "serde")]
        impl<'de> serde::Deserialize<'de> for $name {
            fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                let text = String::deserialize(deserializer)?;
                text.parse().map_err(serde::de::Error::custom)
            }
        }
    };
}

// Wrapped errors delegate display and expose their source.
// Unit variants after the separator carry their own display messages.
macro_rules! define_error {
    (
        $(#[doc = $doc:literal])*
        pub enum $name:ident {
            $(
                $(#[doc = $vdoc:literal])*
                $(#[cfg($cfg:meta)])*
                $variant:ident($ty:ty),
            )*
            $(; $( $(#[doc = $udoc:literal])* $uvar:ident = $umsg:literal, )*)?
        }
    ) => {
        $(#[doc = $doc])*
        #[non_exhaustive]
        #[derive(Debug)]
        pub enum $name {
            $(
                $(#[doc = $vdoc])*
                $(#[cfg($cfg)])*
                $variant($ty),
            )*
            $($(
                $(#[doc = $udoc])*
                $uvar,
            )*)?
        }

        impl std::fmt::Display for $name {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                match self {
                    $( $(#[cfg($cfg)])* Self::$variant(e) => std::fmt::Display::fmt(e, f), )*
                    $($( Self::$uvar => f.write_str($umsg), )*)?
                }
            }
        }

        impl std::error::Error for $name {
            fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
                match self {
                    $( $(#[cfg($cfg)])* Self::$variant(e) => Some(e), )*
                    $($( Self::$uvar => None, )*)?
                }
            }
        }
    };
}

macro_rules! impl_from {
    ($dst:ty: $($src:ty => $var:ident),+ $(,)?) => {$(
        impl From<$src> for $dst {
            fn from(e: $src) -> Self {
                Self::$var(e)
            }
        }
    )+};
}

macro_rules! impl_dag_like {
    (impl [$($gen:tt)*] $ty:ty => $node:ty { $self:ident => $data:expr; $($dag:tt)* }) => {
        impl<$($gen)*> crate::dag::DagLike for $ty {
            type Node = $node;

            fn data(&$self) -> &$node {
                $data
            }

            fn as_dag_node(&$self) -> crate::dag::Dag<Self> {
                $($dag)*
            }
        }
    };
}

macro_rules! impl_ord_by {
    (
        $ty:ty, |$a:ident, $b:ident| eq: $eq:expr, cmp: $cmp:expr
        $(, hash: |$s:ident, $h:ident| $hash:expr)?
    ) => {
        impl PartialEq for $ty {
            fn eq(&self, other: &Self) -> bool {
                let ($a, $b) = (self, other);
                $eq
            }
        }

        impl Eq for $ty {}

        impl PartialOrd for $ty {
            fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
                Some(self.cmp(other))
            }
        }

        impl Ord for $ty {
            fn cmp(&self, other: &Self) -> std::cmp::Ordering {
                let ($a, $b) = (self, other);
                $cmp
            }
        }

        $(impl std::hash::Hash for $ty {
            fn hash<H: std::hash::Hasher>(&self, $h: &mut H) {
                let $s = self;
                $hash
            }
        })?
    };
}

macro_rules! impl_fmt_delegate {
    ($dst:ident => $src:ident for $ty:ty) => {
        impl std::fmt::$dst for $ty {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                std::fmt::$src::fmt(self, f)
            }
        }
    };
}
