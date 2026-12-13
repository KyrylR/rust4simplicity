import SimplicityCore.Spec.Digest

namespace Simplicity

namespace SHA256

/-- FIPS 180-4 §5.3.3 initial hash value `H⁽⁰⁾`. -/
def iv : Hash256 :=
  ⟨0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32,
   0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32⟩

/-- FIPS 180-4 §4.2.2 round constants `K₀ … K₆₃`. -/
def kList : List (BitVec 32) :=
  [ 0x428a2f98#32, 0x71374491#32, 0xb5c0fbcf#32, 0xe9b5dba5#32,
    0x3956c25b#32, 0x59f111f1#32, 0x923f82a4#32, 0xab1c5ed5#32,
    0xd807aa98#32, 0x12835b01#32, 0x243185be#32, 0x550c7dc3#32,
    0x72be5d74#32, 0x80deb1fe#32, 0x9bdc06a7#32, 0xc19bf174#32,
    0xe49b69c1#32, 0xefbe4786#32, 0x0fc19dc6#32, 0x240ca1cc#32,
    0x2de92c6f#32, 0x4a7484aa#32, 0x5cb0a9dc#32, 0x76f988da#32,
    0x983e5152#32, 0xa831c66d#32, 0xb00327c8#32, 0xbf597fc7#32,
    0xc6e00bf3#32, 0xd5a79147#32, 0x06ca6351#32, 0x14292967#32,
    0x27b70a85#32, 0x2e1b2138#32, 0x4d2c6dfc#32, 0x53380d13#32,
    0x650a7354#32, 0x766a0abb#32, 0x81c2c92e#32, 0x92722c85#32,
    0xa2bfe8a1#32, 0xa81a664b#32, 0xc24b8b70#32, 0xc76c51a3#32,
    0xd192e819#32, 0xd6990624#32, 0xf40e3585#32, 0x106aa070#32,
    0x19a4c116#32, 0x1e376c08#32, 0x2748774c#32, 0x34b0bcb5#32,
    0x391c0cb3#32, 0x4ed8aa4a#32, 0x5b9cca4f#32, 0x682e6ff3#32,
    0x748f82ee#32, 0x78a5636f#32, 0x84c87814#32, 0x8cc70208#32,
    0x90befffa#32, 0xa4506ceb#32, 0xbef9a3f7#32, 0xc67178f2#32 ]

theorem kList_length : kList.length = 64 := rfl

/-- Indexed lookup of round constant `Kᵢ` (`0` for `i ≥ 64`). -/
def k (i : Nat) : BitVec 32 := kList.getD i 0#32

-- FIPS 180-4 §3.2 & §4.1.2 bit operations and round functions.
def rotr (x : BitVec 32) (n : Nat) : BitVec 32 := x.rotateRight n
def ch (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : BitVec 32) : BitVec 32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bsig0 (x : BitVec 32) : BitVec 32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def bsig1 (x : BitVec 32) : BitVec 32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def ssig0 (x : BitVec 32) : BitVec 32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
def ssig1 (x : BitVec 32) : BitVec 32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

/-- One SHA-256 compression round (FIPS 180-4 §6.2.2 step 3). -/
def round : Hash256 → BitVec 32 → BitVec 32 → Hash256
  | ⟨a, b, c, d, e, f, g, h⟩, ki, wi =>
    let t1 := h + bsig1 e + ch e f g + ki + wi
    let t2 := bsig0 a + maj a b c
    ⟨t1 + t2, a, b, c, d + t1, e, f, g⟩

/-- Wordwise addition modulo 2³² of two 256-bit states (FIPS 180-4 §6.2.2 step 4). -/
def addState (a b : Hash256) : Hash256 :=
  ⟨a.w0 + b.w0, a.w1 + b.w1, a.w2 + b.w2, a.w3 + b.w3,
   a.w4 + b.w4, a.w5 + b.w5, a.w6 + b.w6, a.w7 + b.w7⟩

/-- Structurally-recursive compression loop driven over round constants with a
sliding 16-word message-schedule window for fast pure-kernel reduction. -/
def compressLoop : List (BitVec 32) → List (BitVec 32) → Hash256 → Hash256
  | [], _, s => s
  | ki :: ks, [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15], s =>
    compressLoop ks
      [w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15,
       ssig1 w14 + w9 + ssig0 w1 + w0] (round s ki w0)
  | _, _, s => s

/-- SHA-256 compression function absorbing a 16-word (512-bit) block into `state`.
Caller must provide `words.length = 16`; other lengths are unspecified total defaults. -/
def compress (state : Hash256) (words : List (BitVec 32)) : Hash256 :=
  addState state (compressLoop kList words state)

/-- Append `Wₜ = σ₁(Wₜ₋₂) + Wₜ₋₇ + σ₀(Wₜ₋₁₅) + Wₜ₋₁₆` to `[W₀, …, Wₜ₋₁]`. -/
def scheduleStep (ws : List (BitVec 32)) : List (BitVec 32) :=
  let t := ws.length
  ws ++ [ssig1 (ws.getD (t - 2) 0#32) + ws.getD (t - 7) 0#32 +
         ssig0 (ws.getD (t - 15) 0#32) + ws.getD (t - 16) 0#32]

def expandScheduleAux : Nat → List (BitVec 32) → List (BitVec 32)
  | 0, ws => ws
  | n + 1, ws => scheduleStep (expandScheduleAux n ws)

/-- Textbook 64-word FIPS 180-4 message schedule `W₀ … W₆₃` expanded from 16 initial words. -/
def expandSchedule (words : List (BitVec 32)) : List (BitVec 32) := expandScheduleAux 48 words

private def IsSchedule (ws : List (BitVec 32)) : Prop :=
  ∀ t (ht : t < ws.length), 16 ≤ t →
    ws[t] = ssig1 ws[t - 2] + ws[t - 7] + ssig0 ws[t - 15] + ws[t - 16]

theorem expandScheduleAux_length (n : Nat) (words : List (BitVec 32)) :
    (expandScheduleAux n words).length = words.length + n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [expandScheduleAux, scheduleStep, ih]; omega

theorem expandSchedule_length (words : List (BitVec 32)) (h : words.length = 16) :
    (expandSchedule words).length = 64 := by rw [expandSchedule, expandScheduleAux_length, h]

private theorem expandScheduleAux_take (n : Nat) (words : List (BitVec 32))
    (h : words.length = 16) : (expandScheduleAux n words).take 16 = words := by
  induction n with
  | zero => exact List.take_of_length_le (by simp [expandScheduleAux, h])
  | succ n ih =>
    have hlen : 16 ≤ (expandScheduleAux n words).length := by rw [expandScheduleAux_length, h]; omega
    simp [expandScheduleAux, scheduleStep, List.take_append_of_le_length hlen, ih]

private theorem scheduleStep_isSchedule {ws : List (BitVec 32)} (hlen : 16 ≤ ws.length)
    (hws : IsSchedule ws) : IsSchedule (scheduleStep ws) := by
  intro t ht h16
  have hle : t ≤ ws.length := by simp [scheduleStep] at ht; omega
  simp only [scheduleStep,
    List.getElem_append_left (by omega : t - 2 < ws.length),
    List.getElem_append_left (by omega : t - 7 < ws.length),
    List.getElem_append_left (by omega : t - 15 < ws.length),
    List.getElem_append_left (by omega : t - 16 < ws.length)]
  if hlt : t < ws.length then
    rw [List.getElem_append_left hlt]; exact hws t hlt h16
  else
    obtain rfl : t = ws.length := by omega
    simp only [List.getElem_append_right (Nat.le_refl _), List.getElem_singleton,
      List.getD, Option.getD_some,
      List.getElem?_eq_getElem (by omega : ws.length - 2 < ws.length),
      List.getElem?_eq_getElem (by omega : ws.length - 7 < ws.length),
      List.getElem?_eq_getElem (by omega : ws.length - 15 < ws.length),
      List.getElem?_eq_getElem (by omega : ws.length - 16 < ws.length)]

private theorem expandScheduleAux_isSchedule (n : Nat) (words : List (BitVec 32))
    (h : words.length = 16) : IsSchedule (expandScheduleAux n words) := by
  induction n with
  | zero =>
    intro t ht h16
    simp [expandScheduleAux, h] at ht
    omega
  | succ n ih => exact scheduleStep_isSchedule (by rw [expandScheduleAux_length, h]; omega) ih

private theorem compressLoop_cons_len16 (ki : BitVec 32) (ks win : List (BitVec 32))
    (s : Hash256) (hwin : win.length = 16) :
    compressLoop (ki :: ks) win s =
      compressLoop ks
        (win.tail ++ [ssig1 (win[14]'(by omega)) + win[9]'(by omega) +
                      ssig0 (win[1]'(by omega)) + win[0]'(by omega)])
        (round s ki (win[0]'(by omega))) := by
  have heq : win = (List.finRange 16).map (fun i => win[i.val]'(by omega)) :=
    List.ext_getElem (by simp [hwin]) (by intro i hi _; simp)
  have htail := congrArg List.tail heq
  exact (congrArg (fun l => compressLoop (ki :: ks) l s) heq).trans (by
    simp only [List.finRange, List.tail] at htail ⊢
    rw [htail]
    rfl)

private theorem compressLoop_eq_foldl :
    ∀ (ks ws win : List (BitVec 32)) (s : Hash256),
      ks.length = ws.length → win.length = 16 →
      win.take (min 16 ws.length) = ws.take 16 → IsSchedule ws →
      compressLoop ks win s = (ks.zip ws).foldl (fun acc (ki, wi) => round acc ki wi) s
  | [], [], _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _, _, _ => by simp at hlen
  | ki :: ks', wi :: ws', win, s, hlen, hwin, htake, hsched => by
    have hidx (j : Nat) (hj : j < min 16 (ws'.length + 1)) :
        win[j]'(by omega) = (wi :: ws')[j]'(by simp; omega) := by
      have h' := congrArg (fun l => l[j]?) htake
      simp only [List.getElem?_take_of_lt (by simp; omega : j < min 16 (wi :: ws').length),
        List.getElem?_take_of_lt (by omega : j < 16),
        List.getElem?_eq_getElem (by omega : j < win.length),
        List.getElem?_eq_getElem (by simp; omega : j < (wi :: ws').length)] at h'
      exact Option.some.inj h'
    rw [compressLoop_cons_len16 ki ks' win s hwin, hidx 0 (by omega), List.zip_cons_cons, List.foldl_cons]
    apply compressLoop_eq_foldl ks' ws' _ (round s ki wi) (by simpa using hlen) (by simp [hwin])
    · apply List.ext_getElem (by simp [hwin])
      intro i hi1 _
      simp only [List.getElem_take]
      have hi_lt : i < min 16 ws'.length := by simp [hwin] at hi1; omega
      if hi15 : i < 15 then
        rw [List.getElem_append_left (by simp [hwin]; omega), List.getElem_tail, hidx (i + 1) (by omega)]
        rfl
      else
        have hi_eq : i = 15 := by omega
        have htail_len : win.tail.length = 15 := by simp [hwin]
        subst hi_eq
        simp only [List.getElem_append_right (by omega : win.tail.length ≤ 15),
          List.getElem_singleton, hidx 14 (by omega), hidx 9 (by omega), hidx 1 (by omega)]
        exact (hsched 16 (by simp; omega) (Nat.le_refl 16)).symm
    · intro t ht h16
      have h := hsched (t + 1) (by simp; omega) (by omega)
      simp only [List.getElem_cons_succ, show t + 1 - 2 = t - 2 + 1 by omega,
        show t + 1 - 7 = t - 7 + 1 by omega, show t + 1 - 15 = t - 15 + 1 by omega,
        show t + 1 - 16 = t - 16 + 1 by omega] at h
      exact h

/-- Fast sliding-window `compress` equals folding `round` over the 64-word `expandSchedule`. -/
theorem compress_eq_schedule_fold (state : Hash256) (words : List (BitVec 32))
    (h : words.length = 16) :
    compress state words =
      addState state
        ((kList.zip (expandSchedule words)).foldl (fun s (ki, wi) => round s ki wi) state) := by
  refine congrArg (addState state) (compressLoop_eq_foldl kList (expandSchedule words) words state ?_ h ?_ ?_)
  · exact kList_length.trans (expandSchedule_length words h).symm
  · rw [expandSchedule_length words h, Nat.min_eq_left (by omega),
        List.take_of_length_le (by omega), expandSchedule]
    exact (expandScheduleAux_take 48 words h).symm
  · rw [expandSchedule]; exact expandScheduleAux_isSchedule 48 words h

/-- Decode big-endian bytes into 32-bit words, four bytes at a time. -/
def bytesToWords : List (BitVec 8) → List (BitVec 32)
  | b0 :: b1 :: b2 :: b3 :: rest => (b0 ++ b1 ++ b2 ++ b3) :: bytesToWords rest
  | _ => []

theorem bytesToWords_length : ∀ bs : List (BitVec 8), (bytesToWords bs).length = bs.length / 4
  | _ :: _ :: _ :: _ :: rest => by
      simp only [bytesToWords, List.length_cons, bytesToWords_length rest]; omega
  | [] | [_] | [_, _] | [_, _, _] => by simp [bytesToWords]

/-- Compress one 64-byte block into `state`.
Caller must provide `block.length = 64`; other lengths are unspecified total defaults. -/
def compressBytes (state : Hash256) (block : List (BitVec 8)) : Hash256 :=
  compress state (bytesToWords block)

/-- Compress `left || right` (`compress_2x32` in Rust). -/
def compress2x32 (iv left right : Hash256) : Hash256 :=
  compress iv
    [left.w0, left.w1, left.w2, left.w3, left.w4, left.w5, left.w6, left.w7,
     right.w0, right.w1, right.w2, right.w3, right.w4, right.w5, right.w6, right.w7]

theorem compress2x32_eq_compressBytes (s l r : Hash256) :
    compress2x32 s l r = compressBytes s (l.toBytes ++ r.toBytes) := by
  simp only [compress2x32, compressBytes, Hash256.toBytes, Hash256.wordToBytes, List.cons_append,
    List.nil_append, bytesToWords, Hash256.wordToBytes_roundtrip]

/-- Compress `[0; 32] || right` (`compress_half` in Rust). -/
def compressHalf (iv right : Hash256) : Hash256 := compress2x32 iv .zero right

theorem compressHalf_eq_compressBytes (s r : Hash256) :
    compressHalf s r = compressBytes s (List.replicate 32 0#8 ++ r.toBytes) := by
  have hzero : Hash256.zero.toBytes = List.replicate 32 0#8 := by decide +kernel
  rw [compressHalf, compress2x32_eq_compressBytes, hzero]

/-- Compress `[0; 24] || be64(weight) || right` (`compress_weight_then_32` in Rust). -/
def compressWeightThen32 (iv : Hash256) (weight : BitVec 64) (right : Hash256) : Hash256 :=
  compress2x32 iv
    ⟨0#32, 0#32, 0#32, 0#32, 0#32, 0#32, weight.extractLsb' 32 32, weight.extractLsb' 0 32⟩ right

/-- Serialize a 64-bit word into 8 big-endian bytes. -/
def u64ToBeBytes (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 56 8, v.extractLsb' 48 8, v.extractLsb' 40 8, v.extractLsb' 32 8,
   v.extractLsb' 24 8, v.extractLsb' 16 8, v.extractLsb' 8 8, v.extractLsb' 0 8]

theorem compressWeightThen32_eq_compressBytes (s : Hash256) (weight : BitVec 64) (r : Hash256) :
    compressWeightThen32 s weight r =
      compressBytes s (List.replicate 24 0#8 ++ u64ToBeBytes weight ++ r.toBytes) := by
  rw [compressWeightThen32, compress2x32_eq_compressBytes]
  congr 2
  have h (a b : Nat) (hb : b + 8 ≤ 32) :
      (weight.extractLsb' a 32).extractLsb' b 8 = weight.extractLsb' (a + b) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', decide_eq_true hi, Bool.true_and,
      decide_eq_true (by omega : b + i < 32)]
    congr 1; omega
  simp only [Hash256.toBytes, Hash256.wordToBytes, u64ToBeBytes, List.replicate, List.cons_append,
    List.nil_append, h 32 24 (by omega), h 32 16 (by omega), h 32 8 (by omega), h 32 0 (by omega),
    h 0 24 (by omega), h 0 16 (by omega), h 0 8 (by omega), h 0 0 (by omega)]
  rfl

/-- FIPS 180-4 §5.1.1 padding: `0x80`, zero-pad to `≡ 56 (mod 64)`, then 64-bit BE bit length. -/
def padding (len : Nat) : List (BitVec 8) :=
  [0x80#8] ++ List.replicate ((119 - len % 64) % 64) 0#8 ++ u64ToBeBytes (BitVec.ofNat 64 (len * 8))

def padMessage (msg : List (BitVec 8)) : List (BitVec 8) := msg ++ padding msg.length

theorem padMessage_length_mod (msg : List (BitVec 8)) : (padMessage msg).length % 64 = 0 := by
  simp [padMessage, padding, u64ToBeBytes]; omega

/-- Iteratively absorb 16-word (512-bit) blocks into `state`. -/
def compressWords (state : Hash256) : List (BitVec 32) → Hash256
  | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 ::
    w8 :: w9 :: w10 :: w11 :: w12 :: w13 :: w14 :: w15 :: rest =>
    compressWords (compress state [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]) rest
  | _ => state

abbrev absorb (s : Hash256) (bs : List (BitVec 8)) :=
  compressWords s (bytesToWords bs)

theorem absorb_block (s : Hash256) (b rest : List (BitVec 8))
    (hb : b.length = 64) :
    absorb s (b ++ rest) = absorb (compressBytes s b) rest := by
  have hwords (xs : List (BitVec 8)) (h : xs.length % 4 = 0) :
      bytesToWords (xs ++ rest) = bytesToWords xs ++ bytesToWords rest := by
    induction xs using bytesToWords.induct with
    | case1 _ _ _ _ _ ih =>
      simp only [List.length_cons] at h
      simp only [List.cons_append, bytesToWords, ih (by omega)]
    | case2 xs hn =>
      match xs with
      | [] => rfl
      | [_] | [_, _] | [_, _, _] => simp at h
      | _ :: _ :: _ :: _ :: _ => exact absurd rfl (hn _ _ _ _ _)
  unfold absorb compressBytes
  rw [hwords b (by omega)]
  have h : (bytesToWords b).length = 16 := by rw [bytesToWords_length, hb]
  generalize bytesToWords b = ws at h ⊢
  have he : ws = (List.finRange 16).map (fun i => ws[i.val]'(by omega)) :=
    List.ext_getElem (by simp [h]) (by intro i hi _; simp)
  rw [he]
  rfl

/-- Full FIPS 180-4 SHA-256 hash of an arbitrary byte list. -/
def hashBytes (msg : List (BitVec 8)) : Hash256 := compressWords iv (bytesToWords (padMessage msg))

/-- BIP-340 tagged-hash midstate: `compress2x32 iv (hashBytes tag) (hashBytes tag)`. -/
def tagBytes (tag : List (BitVec 8)) : Hash256 :=
  let h := hashBytes tag
  compress2x32 iv h h

/-- Encode a UTF-8 `String` as a list of bytes for pure-kernel hash evaluation. -/
def utf8Bytes (s : String) : List (BitVec 8) := s.toByteArray.data.toList.map UInt8.toBitVec

theorem hashBytes_empty :
    hashBytes [] =
      ⟨0xe3b0c442#32, 0x98fc1c14#32, 0x9afbf4c8#32, 0x996fb924#32,
       0x27ae41e4#32, 0x649b934c#32, 0xa495991b#32, 0x7852b855#32⟩ := by decide +kernel

theorem hashBytes_abc :
    hashBytes (utf8Bytes "abc") =
      ⟨0xba7816bf#32, 0x8f01cfea#32, 0x414140de#32, 0x5dae2223#32,
       0xb00361a3#32, 0x96177a9c#32, 0xb410ff61#32, 0xf20015ad#32⟩ := by decide +kernel

theorem hashBytes_56 :
    hashBytes (utf8Bytes "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
      ⟨0x248d6a61#32, 0xd20638b8#32, 0xe5c02693#32, 0x0c3e6039#32,
       0xa33ce459#32, 0x64ff2167#32, 0xf6ecedd4#32, 0x19db06c1#32⟩ := by decide +kernel

theorem tagBytes_type_unit :
    tagBytes (utf8Bytes "Simplicity\x1fType\x1funit") =
      ⟨0x50b38cd7#32, 0x6475ff89#32, 0x29288bfc#32, 0xd0d9df0e#32,
       0x4a241c0a#32, 0x5708572a#32, 0xd264192a#32, 0x4fe67bee#32⟩ := by decide +kernel

end SHA256

end Simplicity
