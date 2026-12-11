//! Pipeline smoke test: the extraction root until the real core lands.
//!
//! Its only job is to prove that Hax, Charon, Aeneas, and Lean agree on a
//! function small enough to read in full.

/// Adds two `u32` values modulo 2³².
///
/// ```
/// assert_eq!(simplicity_core::smoke::add_u32(u32::MAX, 2), 1);
/// ```
#[must_use]
pub fn add_u32(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}

#[cfg(test)]
mod tests {
    use super::add_u32;

    #[test]
    fn wraps_modulo_2_pow_32() {
        assert_eq!(add_u32(2, 3), 5);
        assert_eq!(add_u32(u32::MAX, 1), 0);
    }
}
