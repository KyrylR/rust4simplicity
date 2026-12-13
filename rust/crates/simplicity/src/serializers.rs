// SPDX-License-Identifier: MIT OR Apache-2.0

//! Serde adapters for Simplicity values.

/// Serialize a field using its [`std::fmt::Display`] representation.
///
/// ```rust
/// use simplicity::Value;
///
/// #[derive(serde::Serialize)]
/// struct Example {
///     #[serde(with = "simplicity::serializers::stringify")]
///     value: Value,
/// }
///
/// let example = Example { value: Value::u1(0) };
/// assert_eq!(serde_json::to_value(example).unwrap(), serde_json::json!({ "value": "0b0" }));
/// ```
pub mod stringify {
    use std::fmt::Display;

    use serde::Serializer;

    /// Write the formatted value as a string.
    pub fn serialize<T: Display, S: Serializer>(
        value: &T,
        serializer: S,
    ) -> Result<S::Ok, S::Error> {
        serializer.collect_str(value)
    }

    #[cfg(test)]
    mod tests {
        use serde::Serialize;

        use crate::Value;

        #[test]
        fn can_stringify_value() {
            #[derive(Serialize)]
            struct Example {
                #[serde(with = "crate::serializers::stringify")]
                v: Value,
            }

            for (v, want) in [
                (Value::u1(0), "0b0"),
                (Value::u1(1), "0b1"),
                (Value::u4(6), "0x6"),
            ] {
                assert_eq!(
                    serde_json::to_value(Example { v }).unwrap(),
                    serde_json::json!({ "v": want })
                );
            }
        }
    }
}
