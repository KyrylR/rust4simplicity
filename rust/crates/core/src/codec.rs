//! Canonical Simplicity wire records. Cursors are bit offsets into caller
//! slices. A record retains both case edges, even when one is hidden.
//! Word and fail spans borrow the program bytes, so pass the same bytes to
//! the encoder, arena builder and Bit Machine.

#![allow(
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::manual_unwrap_or_default,
    clippy::manual_unwrap_or,
    reason = "explicit branches avoid unmodeled trait calls during extraction"
)]

use crate::{
    merkle, sha256,
    types::{TY_PROD, TY_SUM, TY_UNIT, TyEntry},
};

pub const DAG_LEN_MAX: u32 = 8_000_000;
pub const MAX_WITNESS_CELLS: u32 = 0x500000;

#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub enum CodecError {
    Eof,
    TrailingBytes,
    Padding,
    Range,
    Workspace,
    Jet,
    FailCode,
    Reserved,
    Child,
    Hidden,
    Order,
    Type,
    WitnessWidth,
    Offset,
}

/// Sticky errors preserve the first failure across a compound record.
/// After a failure discard the cursor and any unpublished output.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub struct BitReader {
    pub pos: u64,
    error: Option<CodecError>,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub struct BitWriter {
    pub pos: u64,
    full: bool,
}

fn fits(bytes: usize, end: u64) -> bool {
    let n = end >> 3u32;
    n < bytes as u64 || (n == bytes as u64 && end & 7 == 0)
}

fn mask(pos: u64) -> u8 {
    0x80u8 >> (pos as u32 & 7)
}

impl BitReader {
    pub fn new(pos: u64) -> Self {
        Self { pos, error: None }
    }

    fn fail(&mut self, err: CodecError) {
        if let None = self.error {
            self.error = Some(err);
        }
    }

    fn reserve(&mut self, n: u32, data: &[u8]) -> bool {
        let end = self.pos.wrapping_add(n as u64);
        if end < self.pos || !fits(data.len(), end) {
            self.fail(CodecError::Eof);
        }
        matches!(self.error, None)
    }

    pub fn read(&mut self, data: &[u8], mut width: u32) -> Result<u32, CodecError> {
        if width > 32 {
            self.fail(CodecError::Range);
        }
        if let Some(e) = self.error {
            return Err(e);
        }
        let mut v = 0u32;
        while width > 0 {
            width -= 1;
            let i = (self.pos >> 3u32) as usize;
            if i >= data.len() || i as u64 != self.pos >> 3u32 || self.pos == u64::MAX {
                self.fail(CodecError::Eof);
                break;
            }
            v = (v << 1u32) | ((data[i] & mask(self.pos) != 0) as u32);
            self.pos = self.pos.wrapping_add(1);
        }
        match self.error {
            Some(e) => Err(e),
            None => Ok(v),
        }
    }

    fn bits(&mut self, data: &[u8], width: u32) -> u32 {
        match self.read(data, width) {
            Ok(v) => v,
            Err(_) => 0,
        }
    }

    pub fn close(mut self, data: &[u8]) -> Result<(), CodecError> {
        if let Some(e) = self.error {
            return Err(e);
        }
        if !fits(data.len(), self.pos) {
            return Err(CodecError::Eof);
        }
        if self.pos <= u64::MAX - 8 && fits(data.len(), self.pos.wrapping_add(8)) {
            return Err(CodecError::TrailingBytes);
        }
        let pad = 0u32.wrapping_sub(self.pos as u32) & 7;
        match self.read(data, pad) {
            Ok(bits) => {
                if bits == 0 {
                    Ok(())
                } else {
                    Err(CodecError::Padding)
                }
            }
            Err(e) => Err(e),
        }
    }
}

impl BitWriter {
    pub fn new(pos: u64) -> Self {
        Self { pos, full: false }
    }

    fn put(&mut self, data: &mut [u8], v: u32, mut width: u32) {
        if self.full || width > 32 {
            self.full = true;
            return;
        }
        while width > 0 {
            width -= 1;
            let i = (self.pos >> 3u32) as usize;
            if i >= data.len() || i as u64 != self.pos >> 3u32 || self.pos == u64::MAX {
                self.full = true;
                break;
            }
            let m = mask(self.pos);
            let b = if (v >> (width & 31)) & 1 == 0 { 0 } else { m };
            data[i] = (data[i] & !m) | b;
            self.pos = self.pos.wrapping_add(1);
        }
    }

    pub fn write(&mut self, data: &mut [u8], v: u32, width: u32) -> Result<(), CodecError> {
        if width > 32 {
            return Err(CodecError::Range);
        }
        self.put(data, v, width);
        if self.full {
            Err(CodecError::Workspace)
        } else {
            Ok(())
        }
    }

    /// Zero the unused low bits and return the unpadded length.
    pub fn finish(mut self, data: &mut [u8]) -> Result<u64, CodecError> {
        let n = self.pos;
        self.put(data, 0, 0u32.wrapping_sub(n as u32) & 7);
        if self.full || !fits(data.len(), self.pos) {
            Err(CodecError::Workspace)
        } else {
            Ok(n)
        }
    }
}

// Each rung reads its bounded length *before* attempting that suffix.
fn suffix(r: &mut BitReader, data: &[u8], n: u32, limit: u32) -> u32 {
    if n > limit {
        r.fail(CodecError::Range);
        0
    } else {
        (1u32 << (n & 31)) | r.bits(data, n)
    }
}

fn natural(r: &mut BitReader, data: &[u8]) -> u32 {
    if r.bits(data, 1) == 0 {
        return 1;
    }
    let mut n = 1;
    if r.bits(data, 1) != 0 {
        if r.bits(data, 1) != 0 {
            if r.bits(data, 1) != 0 {
                if r.bits(data, 1) != 0 {
                    r.fail(CodecError::Range);
                    return 0;
                }
                n = suffix(r, data, n, 1);
            }
            n = suffix(r, data, n, 3);
        }
        n = suffix(r, data, n, 15);
    }
    suffix(r, data, n, 30)
}

pub fn decode_natural(r: &mut BitReader, data: &[u8]) -> Result<u32, CodecError> {
    let n = natural(r, data);
    match r.error {
        Some(e) => Err(e),
        None => Ok(n),
    }
}

pub(crate) fn log2(mut n: u32) -> u32 {
    let mut left = 31u32;
    while left > 0 {
        if n < 2 {
            break;
        }
        n >>= 1u32;
        left -= 1;
    }
    31u32.wrapping_sub(left)
}

fn emit_nat(w: &mut BitWriter, data: &mut [u8], n: u32) {
    let a = log2(n);
    let b = log2(a);
    let c = log2(b);
    let d = log2(c);
    if a != 0 {
        w.put(data, 1, 1);
    }
    if b != 0 {
        w.put(data, 1, 1);
    }
    if c != 0 {
        w.put(data, 1, 1);
    }
    if d != 0 {
        w.put(data, 1, 1);
    }
    w.put(data, 0, 1);
    w.put(data, c, d);
    w.put(data, b, c);
    w.put(data, a, b);
    w.put(data, n, a);
}

pub fn encode_natural(w: &mut BitWriter, data: &mut [u8], n: u32) -> Result<(), CodecError> {
    if n == 0 || n > 0x7fffffff {
        return Err(CodecError::Range);
    }
    emit_nat(w, data, n);
    if w.full {
        Err(CodecError::Workspace)
    } else {
        Ok(())
    }
}

// Generated from Core::encode at 2ed747435aae3702167828fd6d4f109751b44cf2.
// Sorted natural switch paths (5,6,6,6 bits, zero-terminated) and 9-bit
// catalog ID. BY_ID is the inverse permutation. No decoder tree allocation.
#[rustfmt::skip]
const PATHS: [u32; 368] = [
    0x08200000, 0x0840808a, 0x0841808b, 0x0842008c, 0x0842808d, 0x0843008e, 0x0860808f, 0x08618090,
    0x08620091, 0x08628092, 0x08630093, 0x08808085, 0x08818086, 0x08820087, 0x08828088, 0x08830089,
    0x08a0806c, 0x08a1806d, 0x08a2006e, 0x08a28004, 0x08a3006f, 0x08c08070, 0x08c18071, 0x08c20072,
    0x08c28005, 0x08c30073, 0x08e08074, 0x08e18075, 0x08e20076, 0x08e28006, 0x08e30077, 0x09008078,
    0x09018079, 0x0902007a, 0x09028008, 0x0903007b, 0x0920807c, 0x0921807d, 0x0922007e, 0x0922807f,
    0x09230080, 0x09408081, 0x09418082, 0x09420083, 0x09428007, 0x09430084, 0x09608098, 0x09618099,
    0x0962009a, 0x0962809b, 0x0963009c, 0x09818094, 0x09820095, 0x09828096, 0x09830097, 0x09a08066,
    0x09a18067, 0x09a20068, 0x09a28003, 0x09a30069, 0x09a40135, 0x09c0869d, 0x09c088a0, 0x09c08aa4,
    0x09c08ca9, 0x09c1049e, 0x09c106a1, 0x09c108a5, 0x09c10aaa, 0x09c1829f, 0x09c184a2, 0x09c186a6,
    0x09c188ab, 0x09c202a3, 0x09c204a7, 0x09c206ac, 0x09c282a8, 0x09c284ad, 0x09c302ae, 0x09e086af,
    0x09e088b2, 0x09e08ab6, 0x09e08cbb, 0x09e104b0, 0x09e106b3, 0x09e108b7, 0x09e10abc, 0x09e182b1,
    0x09e184b4, 0x09e186b8, 0x09e188bd, 0x09e202b5, 0x09e204b9, 0x09e206be, 0x09e282ba, 0x09e284bf,
    0x09e302c0, 0x0a0086c1, 0x0a0088c4, 0x0a008ac8, 0x0a008ccd, 0x0a0104c2, 0x0a0106c5, 0x0a0108c9,
    0x0a010ace, 0x0a0182c3, 0x0a0184c6, 0x0a0186ca, 0x0a0188cf, 0x0a0202c7, 0x0a0204cb, 0x0a0206d0,
    0x0a0282cc, 0x0a0284d1, 0x0a0302d2, 0x0a2086d3, 0x0a2088d6, 0x0a208ada, 0x0a208cdf, 0x0a2104d4,
    0x0a2106d7, 0x0a2108db, 0x0a210ae0, 0x0a2182d5, 0x0a2184d8, 0x0a2186dc, 0x0a2188e1, 0x0a2202d9,
    0x0a2204dd, 0x0a2206e2, 0x0a2282de, 0x0a2284e3, 0x0a2302e4, 0x0a4086e5, 0x0a4088e6, 0x0a408ae7,
    0x0a408ce8, 0x0a4202e9, 0x0a4204ea, 0x0a4206eb, 0x0a4282ec, 0x0a4284ed, 0x0a4302ee, 0x0a6086ef,
    0x0a6088f0, 0x0a608af1, 0x0a608cf2, 0x0a6202f3, 0x0a6204f4, 0x0a6206f5, 0x0a6282f6, 0x0a6284f7,
    0x0a6302f8, 0x0a80870d, 0x0a80890e, 0x0a808b0f, 0x0a808d10, 0x0a820311, 0x0a820512, 0x0a820713,
    0x0a828314, 0x0a828515, 0x0a830316, 0x0aa086f9, 0x0aa088fa, 0x0aa08afb, 0x0aa08cfc, 0x0aa202fd,
    0x0aa204fe, 0x0aa206ff, 0x0aa28300, 0x0aa28501, 0x0aa30302, 0x0ac08703, 0x0ac08904, 0x0ac08b05,
    0x0ac08d06, 0x0ac20307, 0x0ac20508, 0x0ac20709, 0x0ac2830a, 0x0ac2850b, 0x0ac3030c, 0x0ae20317,
    0x0ae20518, 0x0ae20719, 0x0ae2831a, 0x0ae2851b, 0x0ae3031c, 0x0b018121, 0x0b020122, 0x0b028123,
    0x0b030124, 0x0b218129, 0x0b22012a, 0x0b22812b, 0x0b23012c, 0x0b41811d, 0x0b42011e, 0x0b42811f,
    0x0b430120, 0x0b618125, 0x0b620126, 0x0b628127, 0x0b630128, 0x0b81812d, 0x0b82012e, 0x0b82812f,
    0x0b830130, 0x0ba18131, 0x0ba20132, 0x0ba28133, 0x0ba30134, 0x10218045, 0x10220046, 0x10228047,
    0x10230048, 0x1041800e, 0x1042000f, 0x10428002, 0x10430010, 0x1061800b, 0x1062000c, 0x10628001,
    0x1063000d, 0x10818039, 0x1082003a, 0x1082803b, 0x1083003c, 0x10a18035, 0x10a20036, 0x10a28037,
    0x10a30038, 0x10e18015, 0x10e20016, 0x10e28017, 0x10e30018, 0x11018011, 0x11020012, 0x11028013,
    0x11030014, 0x11218031, 0x11220032, 0x11228033, 0x11230034, 0x11418041, 0x11420042, 0x11428043,
    0x11430044, 0x1161803d, 0x1162003e, 0x1162803f, 0x11630040, 0x1181801d, 0x1182001e, 0x1182801f,
    0x11830020, 0x11a18019, 0x11a2001a, 0x11a2801b, 0x11a3001c, 0x11c18049, 0x11c2004a, 0x11c2804b,
    0x11c3004c, 0x11e1804d, 0x11e2004e, 0x11e2804f, 0x11e30050, 0x12018051, 0x12020052, 0x12028053,
    0x12030054, 0x12218055, 0x12220056, 0x12228057, 0x12230058, 0x12418059, 0x1242005a, 0x1242805b,
    0x1243005c, 0x1261805d, 0x1262005e, 0x1262805f, 0x12630060, 0x12818061, 0x12820062, 0x12828063,
    0x12830064, 0x12a30065, 0x12c18021, 0x12c20022, 0x12c28023, 0x12c30024, 0x12e18025, 0x12e20026,
    0x12e28027, 0x12e30028, 0x13018029, 0x1302002a, 0x1302802b, 0x1303002c, 0x1321802d, 0x1322002e,
    0x1322802f, 0x13230030, 0x1820800a, 0x18210009, 0x18218337, 0x18218538, 0x18218739, 0x1821893a,
    0x18218b3b, 0x18218d3c, 0x18218f3d, 0x1821913e, 0x1821933f, 0x18219540, 0x18220141, 0x18228142,
    0x18230136, 0x2020816d, 0x20400166, 0x2060816c, 0x2080816b, 0x20a00167, 0x20c00168, 0x20e00156,
    0x21000158, 0x21200159, 0x2140015a, 0x2160015b, 0x2180015c, 0x21a0015d, 0x21c0015e, 0x21e00157,
    0x2200015f, 0x22200160, 0x22400161, 0x22600162, 0x22800163, 0x22a00164, 0x22c00165, 0x22e0014e,
    0x2300014f, 0x23200150, 0x23400151, 0x23600152, 0x23800153, 0x23a00154, 0x23c00155, 0x24600144,
    0x24800145, 0x24a00146, 0x24c00147, 0x24e00148, 0x25000149, 0x2520014a, 0x2540014b, 0x2560014c,
    0x2580014d, 0x25c0016a, 0x25e00169, 0x2820016f, 0x2840016e, 0x3820006a, 0x3840006b, 0x38600143,
];

#[rustfmt::skip]
const BY_ID: [u16; 368] = [
      0, 223, 219,  58,  19,  24,  29,  44,  34, 307, 306, 221, 222, 224, 217, 218,
    220, 237, 238, 239, 240, 233, 234, 235, 236, 257, 258, 259, 260, 253, 254, 255,
    256, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304,
    305, 241, 242, 243, 244, 229, 230, 231, 232, 225, 226, 227, 228, 249, 250, 251,
    252, 245, 246, 247, 248, 213, 214, 215, 216, 261, 262, 263, 264, 265, 266, 267,
    268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283,
    284, 285, 286, 287, 288, 289,  55,  56,  57,  59, 365, 366,  16,  17,  18,  20,
     21,  22,  23,  25,  26,  27,  28,  30,  31,  32,  33,  35,  36,  37,  38,  39,
     40,  41,  42,  43,  45,  11,  12,  13,  14,  15,   1,   2,   3,   4,   5,   6,
      7,   8,   9,  10,  51,  52,  53,  54,  46,  47,  48,  49,  50,  61,  65,  69,
     62,  66,  70,  73,  63,  67,  71,  74,  76,  64,  68,  72,  75,  77,  78,  79,
     83,  87,  80,  84,  88,  91,  81,  85,  89,  92,  94,  82,  86,  90,  93,  95,
     96,  97, 101, 105,  98, 102, 106, 109,  99, 103, 107, 110, 112, 100, 104, 108,
    111, 113, 114, 115, 119, 123, 116, 120, 124, 127, 117, 121, 125, 128, 130, 118,
    122, 126, 129, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143,
    144, 145, 146, 147, 148, 149, 150, 151, 152, 163, 164, 165, 166, 167, 168, 169,
    170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 153, 154, 155,
    156, 157, 158, 159, 160, 161, 162, 183, 184, 185, 186, 187, 188, 197, 198, 199,
    200, 189, 190, 191, 192, 201, 202, 203, 204, 193, 194, 195, 196, 205, 206, 207,
    208, 209, 210, 211, 212,  60, 320, 308, 309, 310, 311, 312, 313, 314, 315, 316,
    317, 318, 319, 367, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 343, 344,
    345, 346, 347, 348, 349, 350, 327, 335, 328, 329, 330, 331, 332, 333, 334, 336,
    337, 338, 339, 340, 341, 342, 322, 325, 326, 362, 361, 324, 323, 321, 364, 363,
];

fn path_at(i: u32) -> u32 {
    if (i as usize) < PATHS.len() {
        PATHS[i as usize]
    } else {
        u32::MAX
    }
}

fn lower_bound(prefix: u32) -> u32 {
    let mut lo = 0u32;
    let mut hi = 368u32;
    let mut steps = 9u32;
    while steps > 0 {
        steps -= 1;
        if lo >= hi {
            break;
        }
        let mid = lo.wrapping_add(hi) >> 1u32;
        if path_at(mid) < prefix {
            lo = mid.wrapping_add(1);
        } else {
            hi = mid;
        }
    }
    path_at(lo)
}

/// Decode after the jet tag (11). The network selector is independent of
/// the profile-specific costs and roots, which here remain Core's.
pub fn decode_core_jet_code(
    r: &mut BitReader,
    data: &[u8],
    leading_zero: bool,
) -> Result<u32, CodecError> {
    if leading_zero && r.bits(data, 1) != 0 {
        r.fail(CodecError::Jet);
    }
    let mut prefix = 0u32;
    let mut depth = 4u32;
    let mut id = 0;
    while depth > 0 {
        depth -= 1;
        let n = natural(r, data);
        if n > 63 || (depth == 3 && n > 7) {
            r.fail(CodecError::Jet);
            break;
        }
        let shift = depth.wrapping_mul(6).wrapping_add(9) & 31;
        prefix |= n << shift;
        let row = lower_bound(prefix);
        if row >> shift != prefix >> shift {
            r.fail(CodecError::Jet);
            break;
        }
        if row & !511 == prefix {
            id = row & 511;
            break;
        }
    }
    match r.error {
        Some(e) => Err(e),
        None => Ok(id),
    }
}

pub fn encode_core_jet_code(
    w: &mut BitWriter,
    data: &mut [u8],
    leading_zero: bool,
    id: u32,
) -> Result<(), CodecError> {
    if id as usize >= BY_ID.len() {
        return Err(CodecError::Jet);
    }
    let row = path_at(BY_ID[id as usize] as u32);
    if leading_zero {
        w.put(data, 0, 1);
    }
    let mut depth = 4u32;
    while depth > 0 {
        depth -= 1;
        let n = (row >> (depth.wrapping_mul(6).wrapping_add(9) & 31)) & 63;
        if n == 0 {
            break;
        }
        emit_nat(w, data, n);
    }
    if w.full {
        Err(CodecError::Workspace)
    } else {
        Ok(())
    }
}

/// Legacy Core permits an optional zero selector. A network chooses its
/// own extension branch independently of the inherited Core wire codes.
#[derive(Clone, Copy)]
pub enum Profile {
    Core(bool),
    Bitcoin,
    Elements,
}

/// Encode the selector and switch path after the two-bit jet tag.
pub fn encode_bitcoin_jet_code(
    w: &mut BitWriter,
    data: &mut [u8],
    id: u32,
) -> Result<(), CodecError> {
    use crate::jets::bitcoin::*;
    if id < JET_SIG_ALL_HASH {
        return encode_core_jet_code(w, data, true, id);
    }
    if id >= BITCOIN_JET_COUNT as u32 {
        return Err(CodecError::Jet);
    }
    let (chapter, base) = if id < JET_CHECK_LOCK_HEIGHT {
        (1, JET_SIG_ALL_HASH)
    } else if id < JET_SCRIPT_CMR {
        (2, JET_CHECK_LOCK_HEIGHT)
    } else {
        (3, JET_SCRIPT_CMR)
    };
    w.put(data, 1, 1);
    emit_nat(w, data, chapter);
    emit_nat(w, data, id.wrapping_sub(base).wrapping_add(1));
    if w.full {
        Err(CodecError::Workspace)
    } else {
        Ok(())
    }
}

fn bitcoin_code(r: &mut BitReader, data: &[u8]) -> Result<u32, CodecError> {
    use crate::jets::bitcoin::*;
    if r.bits(data, 1) == 0 {
        return decode_core_jet_code(r, data, false);
    }
    let chapter = natural(r, data);
    let n = natural(r, data);
    let (base, end) = match chapter {
        1 => (JET_SIG_ALL_HASH, JET_CHECK_LOCK_HEIGHT),
        2 => (JET_CHECK_LOCK_HEIGHT, JET_SCRIPT_CMR),
        3 => (JET_SCRIPT_CMR, BITCOIN_JET_COUNT as u32),
        _ => return Err(CodecError::Jet),
    };
    if let Some(e) = r.error {
        return Err(e);
    }
    let id = base.wrapping_add(n).wrapping_sub(1);
    if id < end {
        Ok(id)
    } else {
        Err(CodecError::Jet)
    }
}

/// Encode the selector and switch path after the two-bit jet tag.
pub fn encode_elements_jet_code(
    w: &mut BitWriter,
    data: &mut [u8],
    id: u32,
) -> Result<(), CodecError> {
    use crate::jets::elements::*;
    if id < JET_SIG_ALL_HASH {
        return encode_core_jet_code(w, data, true, id);
    }
    if id >= ELEMENTS_JET_COUNT as u32 {
        return Err(CodecError::Jet);
    }
    let (chapter, base) = if id < JET_CHECK_LOCK_HEIGHT {
        (1, JET_SIG_ALL_HASH)
    } else if id < JET_ISSUANCE {
        (2, JET_CHECK_LOCK_HEIGHT)
    } else if id < JET_SCRIPT_CMR {
        (3, JET_ISSUANCE)
    } else {
        (4, JET_SCRIPT_CMR)
    };
    w.put(data, 1, 1);
    emit_nat(w, data, chapter);
    emit_nat(w, data, id.wrapping_sub(base).wrapping_add(1));
    if w.full {
        Err(CodecError::Workspace)
    } else {
        Ok(())
    }
}

fn elements_code(r: &mut BitReader, data: &[u8]) -> Result<u32, CodecError> {
    use crate::jets::elements::*;
    if r.bits(data, 1) == 0 {
        return decode_core_jet_code(r, data, false);
    }
    let chapter = natural(r, data);
    let n = natural(r, data);
    let (base, end) = match chapter {
        1 => (JET_SIG_ALL_HASH, JET_CHECK_LOCK_HEIGHT),
        2 => (JET_CHECK_LOCK_HEIGHT, JET_ISSUANCE),
        3 => (JET_ISSUANCE, JET_SCRIPT_CMR),
        4 => (JET_SCRIPT_CMR, ELEMENTS_JET_COUNT as u32),
        _ => return Err(CodecError::Jet),
    };
    if let Some(e) = r.error {
        return Err(e);
    }
    let id = base.wrapping_add(n).wrapping_sub(1);
    if id < end {
        Ok(id)
    } else {
        Err(CodecError::Jet)
    }
}

// Natural decoding may run past the first impossible bit. Only on failure,
// binary search the same ordered paths to distinguish an incomplete valid
// prefix from an impossible one, without storing another decoder tree.
fn compare_code(data: &[u8], start: u64, rank: u32, elements: bool) -> (u32, bool) {
    let id = if rank < 368 {
        path_at(rank) & 511
    } else {
        rank
    };
    let mut buf = [0u8; 4];
    let mut w = BitWriter::new(0);
    if elements {
        let _ = encode_elements_jet_code(&mut w, &mut buf, id);
    } else {
        let _ = encode_bitcoin_jet_code(&mut w, &mut buf, id);
    }
    let mut a = BitReader::new(start);
    let mut b = BitReader::new(0);
    let mut left = 22u32;
    let mut less = false;
    while left > 0 {
        let x = a.bits(data, 1);
        let y = b.bits(&buf, 1);
        if let Some(_) = a.error {
            break;
        }
        if x != y {
            less = y < x;
            break;
        }
        left -= 1;
    }
    (22u32.wrapping_sub(left), less)
}

fn reject_network_code(
    r: &mut BitReader,
    data: &[u8],
    start: u64,
    elements: bool,
) -> Result<u32, CodecError> {
    let mut lo = 0u32;
    let mut hi = if elements {
        crate::jets::elements::ELEMENTS_JET_COUNT as u32
    } else {
        crate::jets::bitcoin::BITCOIN_JET_COUNT as u32
    };
    let mut steps = 9u32;
    let mut best = 0;
    while steps > 0 {
        if lo >= hi {
            break;
        }
        steps -= 1;
        let mid = lo.wrapping_add(hi) >> 1u32;
        let (n, less) = compare_code(data, start, mid, elements);
        if n > best {
            best = n;
        }
        if less {
            lo = mid.wrapping_add(1);
        } else {
            hi = mid;
        }
    }
    *r = BitReader::new(start);
    r.bits(data, best.wrapping_add(1));
    r.fail(CodecError::Jet);
    match r.error {
        Some(e) => Err(e),
        None => Err(CodecError::Jet),
    }
}

pub fn decode_bitcoin_jet_code(r: &mut BitReader, data: &[u8]) -> Result<u32, CodecError> {
    if let Some(e) = r.error {
        return Err(e);
    }
    let start = r.pos;
    match bitcoin_code(r, data) {
        Ok(id) => Ok(id),
        Err(_) => reject_network_code(r, data, start, false),
    }
}

pub fn decode_elements_jet_code(r: &mut BitReader, data: &[u8]) -> Result<u32, CodecError> {
    if let Some(e) = r.error {
        return Err(e);
    }
    let start = r.pos;
    match elements_code(r, data) {
        Ok(id) => Ok(id),
        Err(_) => reject_network_code(r, data, start, true),
    }
}

fn decode_jet(r: &mut BitReader, data: &[u8], profile: Profile) -> Result<u32, CodecError> {
    match profile {
        Profile::Core(net) => decode_core_jet_code(r, data, net),
        Profile::Bitcoin => decode_bitcoin_jet_code(r, data),
        Profile::Elements => decode_elements_jet_code(r, data),
    }
}

fn encode_jet(
    w: &mut BitWriter,
    out: &mut [u8],
    profile: Profile,
    id: u32,
) -> Result<(), CodecError> {
    match profile {
        Profile::Core(net) => encode_core_jet_code(w, out, net, id),
        Profile::Bitcoin => encode_bitcoin_jet_code(w, out, id),
        Profile::Elements => encode_elements_jet_code(w, out, id),
    }
}

/// Prefix values, right-padded to five bits for shorter tags.
pub const COMP: u32 = 0;
pub const CASE: u32 = 1;
pub const PAIR: u32 = 2;
pub const DISCONNECT: u32 = 3;
pub const INJL: u32 = 4;
pub const INJR: u32 = 5;
pub const TAKE: u32 = 6;
pub const DROP: u32 = 7;
pub const IDEN: u32 = 8;
pub const UNIT: u32 = 9;
pub const FAIL: u32 = 10;
pub const HIDDEN: u32 = 12;
pub const WITNESS: u32 = 14;
pub const WORD: u32 = 16;
pub const JET: u32 = 24;

#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub enum Mode {
    Redeem,
    Expression,
}

/// Absolute child indices. For leaves, left is a hidden digest index, jet
/// ID or program bit offset (word/fail), and right is the word exponent.
#[derive(Clone, Copy)]
#[cfg_attr(not(hax), derive(Debug, PartialEq, Eq))]
pub struct WireNode {
    pub tag: u32,
    pub left: u32,
    pub right: u32,
}

pub const EMPTY_WIRE: WireNode = WireNode {
    tag: UNIT,
    left: 0,
    right: 0,
};

pub(crate) fn digest(r: &mut BitReader, data: &[u8]) -> Result<[u8; 32], CodecError> {
    let mut d = [0; 32];
    let mut left = 32u32;
    while left > 0 {
        left -= 1;
        let i = 31u32.wrapping_sub(left) as usize;
        if i < 32 {
            d[i] = r.bits(data, 8) as u8;
        }
    }
    match r.error {
        Some(e) => Err(e),
        None => Ok(d),
    }
}

fn child(r: &mut BitReader, data: &[u8], i: u32) -> u32 {
    let d = natural(r, data);
    if d > i {
        r.fail(CodecError::Child);
    }
    i.wrapping_sub(d)
}

fn read_tag(r: &mut BitReader, data: &[u8]) -> u32 {
    let mut tag = r.bits(data, 2) << 3u32;
    if tag < WORD {
        tag |= r.bits(data, 2) << 1u32;
        if tag < HIDDEN {
            tag |= r.bits(data, 1);
        }
    }
    tag
}

fn decode_record(
    r: &mut BitReader,
    data: &[u8],
    mode: Mode,
    network: Profile,
    i: u32,
    hidden: &mut [[u8; 32]],
    used: &mut u32,
) -> Result<WireNode, CodecError> {
    let tag = read_tag(r, data);
    let mut left = 0;
    let mut right = 0;
    match tag {
        0..=7 => {
            left = child(r, data, i);
            if tag <= DISCONNECT {
                right = child(r, data, i);
            }
        }
        JET => match decode_jet(r, data, network) {
            Ok(id) => left = id,
            Err(e) => return Err(e),
        },
        HIDDEN => {
            left = *used;
            match digest(r, data) {
                Ok(d) if (left as usize) < hidden.len() => {
                    hidden[left as usize] = d;
                    *used = left.wrapping_add(1);
                }
                Ok(_) => return Err(CodecError::Workspace),
                Err(e) => return Err(e),
            }
        }
        WORD | FAIL => {
            let mut width = 512;
            if tag == FAIL {
                if let Mode::Redeem = mode {
                    r.fail(CodecError::FailCode);
                }
            } else {
                right = natural(r, data).wrapping_sub(1);
                if right >= 32 {
                    r.fail(CodecError::Range);
                }
                width = 1u32 << (right & 31);
            }
            if r.reserve(width, data) {
                left = r.pos as u32;
                r.pos = r.pos.wrapping_add(width as u64);
                if r.pos > u32::MAX as u64 {
                    r.fail(CodecError::Offset);
                }
            }
        }
        11 => r.fail(CodecError::Reserved),
        _ => {}
    }
    match r.error {
        Some(e) => Err(e),
        None => Ok(WireNode { tag, left, right }),
    }
}

pub(crate) fn check_edges(wire: &[WireNode], i: u32, n: WireNode) -> Result<(), CodecError> {
    if n.tag >= IDEN {
        return Ok(());
    }
    if n.left >= i || n.left as usize >= wire.len() {
        return Err(CodecError::Child);
    }
    let l = wire[n.left as usize].tag == HIDDEN;
    let mut r = false;
    if n.tag <= DISCONNECT {
        if n.right >= i || n.right as usize >= wire.len() {
            return Err(CodecError::Child);
        }
        r = wire[n.right as usize].tag == HIDDEN;
    }
    if (l || r) && (n.tag != CASE || l == r) {
        Err(CodecError::Hidden)
    } else {
        Ok(())
    }
}

// A completed subtree is exactly a prefix. No visited bitmap is needed.
// Stack entries pack the next edge in their two low bits.
pub(crate) fn canonical(
    wire: &[WireNode],
    count: u32,
    stack: &mut [u32],
) -> Result<(), CodecError> {
    if count == 0 || count > DAG_LEN_MAX {
        return Err(CodecError::Range);
    }
    if count as usize > wire.len() || count as usize > stack.len() || stack.is_empty() {
        return Err(CodecError::Workspace);
    }
    let root = count.wrapping_sub(1);
    if root as usize >= wire.len() {
        return Err(CodecError::Workspace);
    }
    if wire[root as usize].tag == HIDDEN {
        return Err(CodecError::Hidden);
    }
    stack[0] = root << 2u32;
    let mut sp = 1u32;
    let mut next = 0u32;
    let mut steps = count.wrapping_mul(3);
    let mut result = Err(CodecError::Order);
    while steps > 0 {
        steps -= 1;
        let top = sp.wrapping_sub(1) as usize;
        if top >= stack.len() {
            break;
        }
        let frame = stack[top];
        let i = frame >> 2u32;
        if i as usize >= wire.len() {
            break;
        }
        let n = wire[i as usize];
        let edge = frame & 3;
        if edge == 0 && n.tag < IDEN || edge == 1 && n.tag <= DISCONNECT {
            stack[top] = frame.wrapping_add(1);
            let c = if edge == 0 { n.left } else { n.right };
            if c >= i {
                result = Err(CodecError::Child);
                break;
            }
            if c >= next {
                if sp as usize >= stack.len() {
                    break;
                }
                stack[sp as usize] = c << 2u32;
                sp = sp.wrapping_add(1);
            }
        } else {
            if i != next {
                break;
            }
            next = next.wrapping_add(1);
            sp = sp.wrapping_sub(1);
            if sp == 0 {
                if next == count {
                    result = Ok(());
                }
                break;
            }
        }
    }
    result
}

/// Decode and close one program. Returns (wire count, hidden count).
/// Wire and DFS scratch each need one entry per record.
pub fn decode_wire_dag(
    data: &[u8],
    mode: Mode,
    leading_zero: bool,
    wire: &mut [WireNode],
    hidden: &mut [[u8; 32]],
    stack: &mut [u32],
) -> Result<(u32, u32), CodecError> {
    decode_profile(data, mode, Profile::Core(leading_zero), wire, hidden, stack)
}

pub fn decode_profile(
    data: &[u8],
    mode: Mode,
    profile: Profile,
    wire: &mut [WireNode],
    hidden: &mut [[u8; 32]],
    stack: &mut [u32],
) -> Result<(u32, u32), CodecError> {
    let mut r = BitReader::new(0);
    let count = match decode_natural(&mut r, data) {
        Ok(n) => n,
        Err(e) => return Err(e),
    };
    if count == 0 || count > DAG_LEN_MAX {
        return Err(CodecError::Range);
    }
    if !r.reserve(count.wrapping_mul(2), data) {
        return Err(CodecError::Eof);
    }
    if count as usize > wire.len() || count as usize > stack.len() {
        return Err(CodecError::Workspace);
    }
    let mut left = count;
    let mut used = 0;
    while left > 0 {
        let i = count.wrapping_sub(left);
        left -= 1;
        let n = match decode_record(&mut r, data, mode, profile, i, hidden, &mut used) {
            Ok(n) => n,
            Err(e) => {
                r.fail(e);
                break;
            }
        };
        if let Err(e) = check_edges(wire, i, n) {
            r.fail(e);
            break;
        }
        if i as usize >= wire.len() {
            r.fail(CodecError::Workspace);
            break;
        }
        wire[i as usize] = n;
    }
    if let Some(e) = r.error {
        return Err(e);
    }
    if let Err(e) = canonical(wire, count, stack) {
        return Err(e);
    }
    match r.close(data) {
        Ok(()) => Ok((count, used)),
        Err(e) => Err(e),
    }
}

fn copy_span(
    w: &mut BitWriter,
    out: &mut [u8],
    data: &[u8],
    pos: u32,
    mut width: u32,
) -> Result<(), CodecError> {
    let mut r = BitReader::new(pos as u64);
    if !r.reserve(width, data) {
        return Err(CodecError::Eof);
    }
    while width > 0 {
        width -= 1;
        w.put(out, r.bits(data, 1), 1);
        if w.full {
            break;
        }
    }
    if w.full {
        Err(CodecError::Workspace)
    } else {
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
fn encode_record(
    w: &mut BitWriter,
    out: &mut [u8],
    data: &[u8],
    hidden: &[[u8; 32]],
    mode: Mode,
    network: Profile,
    i: u32,
    n: WireNode,
) -> Result<(), CodecError> {
    match n.tag {
        0..=9 => {
            w.put(out, n.tag, 5);
            if n.tag < IDEN {
                emit_nat(w, out, i.wrapping_sub(n.left));
            }
            if n.tag <= DISCONNECT {
                emit_nat(w, out, i.wrapping_sub(n.right));
            }
        }
        HIDDEN => {
            if n.left as usize >= hidden.len() {
                return Err(CodecError::Workspace);
            }
            w.put(out, 6, 4);
            return copy_span(w, out, &hidden[n.left as usize], 0, 256);
        }
        WITNESS => w.put(out, 7, 4),
        JET => {
            w.put(out, 3, 2);
            return encode_jet(w, out, network, n.left);
        }
        WORD => {
            if n.right >= 32 {
                return Err(CodecError::Range);
            }
            w.put(out, 2, 2);
            emit_nat(w, out, n.right.wrapping_add(1));
            return copy_span(w, out, data, n.left, 1u32 << (n.right & 31));
        }
        FAIL => {
            if let Mode::Redeem = mode {
                return Err(CodecError::FailCode);
            }
            w.put(out, FAIL, 5);
            return copy_span(w, out, data, n.left, 512);
        }
        _ => return Err(CodecError::Reserved),
    }
    if w.full {
        Err(CodecError::Workspace)
    } else {
        Ok(())
    }
}

/// Encode the exact wire slice, preserving sharing and hidden digests.
pub fn encode_wire_dag(
    wire: &[WireNode],
    hidden: &[[u8; 32]],
    data: &[u8],
    mode: Mode,
    leading_zero: bool,
    stack: &mut [u32],
    out: &mut [u8],
) -> Result<u64, CodecError> {
    encode_profile(
        wire,
        hidden,
        data,
        mode,
        Profile::Core(leading_zero),
        stack,
        out,
    )
}

pub fn encode_profile(
    wire: &[WireNode],
    hidden: &[[u8; 32]],
    data: &[u8],
    mode: Mode,
    profile: Profile,
    stack: &mut [u32],
    out: &mut [u8],
) -> Result<u64, CodecError> {
    if wire.len() > DAG_LEN_MAX as usize {
        return Err(CodecError::Range);
    }
    let count = wire.len() as u32;
    if let Err(e) = canonical(wire, count, stack) {
        return Err(e);
    }
    let mut w = BitWriter::new(0);
    emit_nat(&mut w, out, count);
    let mut left = count;
    let mut status = Ok(());
    while left > 0 {
        let i = count.wrapping_sub(left);
        left -= 1;
        if i as usize >= wire.len() {
            status = Err(CodecError::Workspace);
            break;
        }
        let n = wire[i as usize];
        status = check_edges(wire, i, n);
        if let Err(_) = status {
            break;
        }
        status = encode_record(&mut w, out, data, hidden, mode, profile, i, n);
        if let Err(_) = status {
            break;
        }
    }
    match status {
        Ok(()) => w.finish(out),
        Err(e) => Err(e),
    }
}

/// Balanced scribe tree, maintaining one subtree per occupied binary digit
/// of the bit count. The earlier subtree is always the left child.
pub fn word_cmr(n: u32, word_bits: &[u8], bit_off: u32) -> Result<[u8; 32], CodecError> {
    if n >= 32 {
        return Err(CodecError::Range);
    }
    let width = 1u32 << (n & 31);
    let mut r = BitReader::new(bit_off as u64);
    if !r.reserve(width, word_bits) {
        return Err(CodecError::Eof);
    }
    let u = merkle::tmr_unit();
    let mut t = merkle::tmr_sum(&u, &u);
    let zero = merkle::cmr_injl(&merkle::cmr_unit());
    let one = merkle::cmr_injr(&merkle::cmr_unit());
    let mut tree = [[0u8; 32]; 32];
    let mut left = width;
    while left > 0 {
        let mut i = width.wrapping_sub(left);
        left -= 1;
        let mut h = if r.bits(word_bits, 1) == 0 { zero } else { one };
        let mut levels = 31u32;
        while levels > 0 {
            if i & 1 == 0 {
                break;
            }
            levels -= 1;
            let k = 30u32.wrapping_sub(levels) as usize;
            if k < 32 {
                h = merkle::cmr_pair(&tree[k], &h);
            }
            i >>= 1u32;
        }
        let j = 31u32.wrapping_sub(levels) as usize;
        if j < 32 {
            tree[j] = h;
        }
    }
    let mut depth = n;
    while depth > 0 {
        depth -= 1;
        t = merkle::tmr_prod(&t, &t);
    }
    let s = tree[(n & 31) as usize];
    Ok(merkle::cmr_jet(
        width as u64,
        &merkle::ihr_finalize(&s, &u, &t),
    ))
}

// Length is bounded by the per-value cell limit. The unconsumed suffix
// of the block is always zero, including after a block boundary.
struct BitHash {
    state: [u32; 8],
    block: [u8; 64],
    len: u32,
}

impl BitHash {
    fn push(&mut self, bit: u32) {
        let i = ((self.len >> 3u32) & 63) as usize;
        if bit != 0 && i < 64 {
            self.block[i] |= mask(self.len as u64);
        }
        self.len = self.len.wrapping_add(1);
        if self.len & 511 == 0 {
            self.state = sha256::compress(self.state, &self.block);
            self.block = [0; 64];
        }
    }

    fn finish(mut self) -> [u8; 32] {
        let len = self.len;
        self.push(1);
        if len & 511 >= 448 && len & 511 != 511 {
            self.state = sha256::compress(self.state, &self.block);
            self.block = [0; 64];
        }
        let b = len.to_be_bytes();
        self.block[60] = b[0];
        self.block[61] = b[1];
        self.block[62] = b[2];
        self.block[63] = b[3];
        sha256::state_to_bytes(sha256::compress(self.state, &self.block))
    }
}

/// Read one compact value and return its hash. The output cursor advances
/// by its padded width. The stack needs at most one slot per type entry.
/// Zero-width products are skipped as a whole, even for shared type DAGs.
pub fn hash_compact_value_and_materialize(
    r: &mut BitReader,
    compact: &[u8],
    tys: &[TyEntry],
    ty: u32,
    stack: &mut [u32],
    w: &mut BitWriter,
    witness_bits: &mut [u8],
) -> Result<[u8; 32], CodecError> {
    if ty as usize >= tys.len() {
        return Err(CodecError::Type);
    }
    let width = tys[ty as usize].bit_width;
    if width > MAX_WITNESS_CELLS {
        return Err(CodecError::WitnessWidth);
    }
    let end = w.pos.wrapping_add(width as u64);
    if end < w.pos || end > u32::MAX as u64 {
        return Err(CodecError::Offset);
    }
    if !fits(witness_bits.len(), end) {
        return Err(CodecError::Workspace);
    }
    let mut h = BitHash {
        state: sha256::IV,
        block: [0; 64],
        len: 0,
    };
    let mut cur = ty;
    let mut sp = 0u32;
    // At most width sum tags and width-1 productive forks. Between
    // them every product with one empty child strictly decreases cur.
    let mut steps =
        (2u64.wrapping_mul(width as u64).wrapping_add(1)).wrapping_mul((ty as u64).wrapping_add(1));
    let mut done = false;
    while steps > 0 {
        steps -= 1;
        if cur as usize >= tys.len() {
            break;
        }
        let t = tys[cur as usize];
        if t.bit_width == 0 {
            if t.tag != TY_UNIT && t.tag != TY_PROD {
                break;
            }
            if sp == 0 {
                done = true;
                break;
            }
            sp = sp.wrapping_sub(1);
            if sp as usize >= stack.len() {
                break;
            }
            cur = stack[sp as usize];
        } else {
            if t.left >= cur
                || t.right >= cur
                || t.left as usize >= tys.len()
                || t.right as usize >= tys.len()
            {
                break;
            }
            let a = tys[t.left as usize].bit_width;
            let b = tys[t.right as usize].bit_width;
            if t.tag == TY_PROD {
                if a > t.bit_width || b != t.bit_width.wrapping_sub(a) {
                    break;
                }
                if a == 0 {
                    cur = t.right;
                } else {
                    if b != 0 {
                        if sp as usize >= stack.len() {
                            r.fail(CodecError::Workspace);
                            break;
                        }
                        stack[sp as usize] = t.right;
                        sp = sp.wrapping_add(1);
                    }
                    cur = t.left;
                }
            } else if t.tag == TY_SUM {
                let m = if a > b { a } else { b };
                if m != t.bit_width.wrapping_sub(1) {
                    break;
                }
                let bit = r.bits(compact, 1);
                if let Some(_) = r.error {
                    break;
                }
                h.push(bit);
                w.put(witness_bits, bit, 1);
                cur = if bit == 0 { t.left } else { t.right };
                let mut pad = m.wrapping_sub(if bit == 0 { a } else { b });
                while pad > 0 {
                    pad -= 1;
                    w.put(witness_bits, 0, 1);
                }
            } else {
                break;
            }
        }
    }
    if let Some(e) = r.error {
        return Err(e);
    }
    if w.full {
        return Err(CodecError::Workspace);
    }
    if !done || w.pos != end {
        return Err(CodecError::Type);
    }
    Ok(h.finish())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::types::{ty_push_sum, ty_push_word, ty_unit_entry};

    fn hex(d: [u8; 32]) -> String {
        d.iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn natural_rejects_two_to_the_31() {
        assert_eq!(
            decode_natural(&mut BitReader::new(0), &[0xf0, 0xf0, 0, 0, 0, 0]),
            Err(CodecError::Range)
        );
    }

    #[test]
    fn streams_and_ladder() {
        for (v, bits) in [
            (1, "0"),
            (2, "100"),
            (3, "101"),
            (4, "110000"),
            (5, "110001"),
        ] {
            let mut data = [0xff];
            let mut w = BitWriter::new(0);
            encode_natural(&mut w, &mut data, v).unwrap();
            assert_eq!(w.finish(&mut data), Ok(bits.len() as u64));
            assert_eq!(format!("{:08b}", data[0]), format!("{bits:0<8}"));
        }
        for offset in 0..8 {
            for v in (1..=65536).chain([0x3fff_ffff, 0x4000_0000, 0x7fff_ffff]) {
                let mut bytes = [0xff; 8];
                let mut w = BitWriter::new(offset);
                encode_natural(&mut w, &mut bytes, v).unwrap();
                let n = w.finish(&mut bytes).unwrap();
                let mut r = BitReader::new(offset);
                assert_eq!(decode_natural(&mut r, &bytes), Ok(v));
                assert_eq!(r.pos, n);
                assert_eq!(r.close(&bytes[..n.div_ceil(8) as usize]), Ok(()));
            }
        }
        for v in [0, 0x8000_0000, u32::MAX] {
            assert_eq!(
                encode_natural(&mut BitWriter::new(0), &mut [0; 8], v),
                Err(CodecError::Range)
            );
        }
        let mut r = BitReader::new(3);
        assert_eq!(decode_natural(&mut r, &[0xff]), Err(CodecError::Range));
        assert_eq!(r.pos, 8);
        assert_eq!(
            decode_natural(&mut BitReader::new(4), &[0xff]),
            Err(CodecError::Eof)
        );
        assert_eq!(
            BitReader::new(0).close(&[0]),
            Err(CodecError::TrailingBytes)
        );
        assert_eq!(BitReader::new(1).close(&[1]), Err(CodecError::Padding));
        assert_eq!(BitReader::new(8).read(&[0], 1), Err(CodecError::Eof));
        assert_eq!(
            BitWriter::new(8).write(&mut [0], 1, 1),
            Err(CodecError::Workspace)
        );
    }

    #[test]
    fn jet_paths() {
        for network in [false, true] {
            for id in 0..368 {
                for off in 0..8 {
                    let mut buf = [0xff; 4];
                    let mut w = BitWriter::new(off);
                    encode_core_jet_code(&mut w, &mut buf, network, id).unwrap();
                    let mut r = BitReader::new(off);
                    assert_eq!(decode_core_jet_code(&mut r, &buf, network), Ok(id));
                    assert_eq!(r.pos, w.pos);
                }
            }
        }
        assert_eq!(
            decode_core_jet_code(&mut BitReader::new(0), &[0x80], true),
            Err(CodecError::Jet)
        );
        assert_eq!(
            decode_core_jet_code(&mut BitReader::new(7), &[0], false),
            Err(CodecError::Eof)
        );
    }

    fn decode(data: &[u8]) -> Result<(u32, u32), CodecError> {
        decode_wire_dag(
            data,
            Mode::Redeem,
            false,
            &mut [EMPTY_WIRE; 8],
            &mut [[0; 32]; 3],
            &mut [0; 8],
        )
    }

    #[test]
    fn wire_errors_and_entropy() {
        assert_eq!(decode(&[0x24]), Ok((1, 0)));
        assert_eq!(decode(&[0x25]), Err(CodecError::Padding));
        assert_eq!(decode(&[0x24, 0]), Err(CodecError::TrailingBytes));
        assert_eq!(decode(&[0x28]), Err(CodecError::FailCode));
        assert_eq!(decode(&[0x2c]), Err(CodecError::Reserved));
        assert_eq!(decode(&[0x10]), Err(CodecError::Child));
        assert_eq!(decode(&[0x40]), Ok((1, 0)));
        let mut data = [0xa5; 65];
        data[0] = 0x2a;
        data[64] = 0x80;
        let mut wire = [EMPTY_WIRE];
        let mut stack = [0];
        let mut out = [0; 65];
        decode_wire_dag(
            &data,
            Mode::Expression,
            false,
            &mut wire,
            &mut [],
            &mut stack,
        )
        .unwrap();
        assert_eq!(
            encode_wire_dag(
                &wire,
                &[],
                &data,
                Mode::Expression,
                false,
                &mut stack,
                &mut out
            ),
            Ok(518)
        );
        assert_eq!(out, data);
        for (count, error) in [
            (DAG_LEN_MAX, CodecError::Eof),
            (DAG_LEN_MAX + 1, CodecError::Range),
        ] {
            let mut buf = [0; 8];
            encode_natural(&mut BitWriter::new(0), &mut buf, count).unwrap();
            assert_eq!(decode(&buf), Err(error));
        }
        for (depth, error) in [(32, CodecError::Eof), (33, CodecError::Range)] {
            let mut buf = [0x40, 0, 0];
            encode_natural(&mut BitWriter::new(3), &mut buf, depth).unwrap();
            assert_eq!(decode(&buf), Err(error));
        }
    }

    #[test]
    fn hidden_and_postorder() {
        let leaf = EMPTY_WIRE;
        let h = WireNode {
            tag: HIDDEN,
            ..leaf
        };
        let pair = WireNode {
            tag: PAIR,
            left: 0,
            right: 1,
        };
        let mut stack = [0; 3];
        assert_eq!(canonical(&[h], 1, &mut stack), Err(CodecError::Hidden));
        assert_eq!(
            canonical(&[leaf, leaf], 2, &mut stack),
            Err(CodecError::Order)
        );
        assert_eq!(
            canonical(
                &[
                    leaf,
                    leaf,
                    WireNode {
                        left: 1,
                        right: 0,
                        ..pair
                    }
                ],
                3,
                &mut stack
            ),
            Err(CodecError::Order)
        );
        assert_eq!(
            canonical(&[leaf, WireNode { right: 0, ..pair }], 2, &mut stack),
            Ok(())
        );
        assert_eq!(check_edges(&[h, leaf], 2, pair), Err(CodecError::Hidden));
        assert_eq!(
            check_edges(&[h, h], 2, WireNode { tag: CASE, ..pair }),
            Err(CodecError::Hidden)
        );
        // Check the decoder too, independently of encoder validation.
        for (count, tags) in [
            (1, &[HIDDEN][..]),
            (2, &[HIDDEN, TAKE]),
            (3, &[HIDDEN, HIDDEN, CASE]),
        ] {
            let mut buf = [0; 72];
            let mut w = BitWriter::new(0);
            emit_nat(&mut w, &mut buf, count);
            for &tag in tags {
                if tag == HIDDEN {
                    w.put(&mut buf, 6, 4);
                    w.pos += 256;
                } else {
                    w.put(&mut buf, tag, 5);
                    if tag == CASE {
                        emit_nat(&mut w, &mut buf, 2);
                    }
                    emit_nat(&mut w, &mut buf, 1);
                }
            }
            assert_eq!(
                decode(&buf[..w.pos.div_ceil(8) as usize]),
                Err(CodecError::Hidden)
            );
        }
    }

    #[test]
    fn words_and_compact_sums() {
        assert_eq!(
            hex(word_cmr(0, &[0], 0).unwrap()),
            "a51cfd799d0bc368f48208032fc3881953f35aa7fd2b985cb237cbad143e30d2"
        );
        assert_eq!(
            hex(word_cmr(2, &[0x05, 0], 5).unwrap()),
            "4fbec07310c9002d6becdcebbd8432ba8673a186f3ba8be211ff17fdc3195ad4"
        );
        assert_eq!(word_cmr(31, &[], 0), Err(CodecError::Eof));
        assert_eq!(word_cmr(32, &[], 0), Err(CodecError::Range));
        let mut tys = [ty_unit_entry(); 6];
        let mut tmrs = [[0; 32]; 6];
        let mut len = 0;
        let byte = ty_push_word(&mut tys, &mut tmrs, &mut len, 3).unwrap();
        let sum = ty_push_sum(&mut tys, &mut tmrs, &mut len, 0, byte).unwrap();
        let mut r = BitReader::new(0);
        let mut w = BitWriter::new(2);
        let mut out = [0xff; 3];
        let compact = [0x69, 0x40]; // 0, 1·10100101
        let mut stack = [0; 6];
        let h = hash_compact_value_and_materialize(
            &mut r, &compact, &tys, sum, &mut stack, &mut w, &mut out,
        )
        .unwrap();
        assert_eq!(
            hex(h),
            "bd4f9e98beb68c6ead3243b1b4c7fed75fa4feaab1f84795cbd8a98676a2a375"
        );
        assert_eq!((r.pos, w.pos), (1, 11));
        hash_compact_value_and_materialize(
            &mut r, &compact, &tys, sum, &mut stack, &mut w, &mut out,
        )
        .unwrap();
        assert_eq!((r.pos, w.pos), (10, 20));
        assert_eq!(out, [0xc0, 0x1a, 0x5f]);
        assert_eq!(r.close(&compact), Ok(()));
    }

    #[test]
    fn bit_padding_crosses_blocks() {
        for len in [0usize, 1, 7, 8, 447, 448, 511, 512, 513, 1024] {
            let mut h = BitHash {
                state: sha256::IV,
                block: [0; 64],
                len: 0,
            };
            let mut padded = vec![0u8; (len + 65).div_ceil(512) * 64];
            for i in 0..len {
                let bit = (i % 3 == 0) as u32;
                h.push(bit);
                padded[i / 8] |= (bit as u8) << (7 - i % 8);
            }
            if len % 8 == 0 {
                assert_eq!(sha256::hash_bytes(&padded[..len / 8]), {
                    let copy = BitHash {
                        state: h.state,
                        block: h.block,
                        len: h.len,
                    };
                    copy.finish()
                });
            }
            padded[len / 8] |= 0x80 >> (len % 8);
            let off = padded.len() - 8;
            padded[off..].copy_from_slice(&(len as u64).to_be_bytes());
            let mut state = sha256::IV;
            for block in padded.as_chunks::<64>().0 {
                state = sha256::compress(state, block);
            }
            assert_eq!(h.finish(), sha256::state_to_bytes(state));
        }
    }
}
