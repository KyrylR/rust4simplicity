import Arm.Cosim

/-! # Directed hardware co-simulation

Compare the patched scalar and UMADDL instructions on an AArch64 host and in LNSym.
Each case fixes selected registers and leaves the rest of the registers and data window randomized.
The harness compares the registers, flags, SP, data window and next PC.
The cases cover every test bit, condition code, extend mode and shift, plus edge offsets and register 31.
Bits 4–14 and 40 of `Cosim.init_sp` expose a mistaken SP read when `TBZ` or `TBNZ` should read ZR.

`just bin-cosim` runs this from LNSym's checkout on an AArch64 host. -/

open BitVec Cosim

/-- An instruction word and fixed values for some GPRs. -/
abbrev Case := Nat × List (Nat × BitVec 64)

/-! ## Encoders derived from the Arm Architecture Reference Manual -/

def umaddl (Rn Rm Ra Rd : Nat) : Nat :=
  0x9ba00000 ||| Rm <<< 16 ||| Ra <<< 10 ||| Rn <<< 5 ||| Rd

def tbz (bit op Rt : Nat) (back : Bool) : Nat :=
  (bit / 32) <<< 31 ||| 0b011011 <<< 25 ||| op <<< 24 ||| (bit % 32) <<< 19 |||
  (if back then 0x3fff else 2) <<< 5 ||| Rt

def csel (sf op op2 cond Rn Rm Rd : Nat) : Nat :=
  sf <<< 31 ||| op <<< 30 ||| 0b11010100 <<< 21 ||| Rm <<< 16 ||| cond <<< 12 |||
  op2 <<< 10 ||| Rn <<< 5 ||| Rd

def addExt (sf op S opt option imm3 Rn Rm Rd : Nat) : Nat :=
  sf <<< 31 ||| op <<< 30 ||| S <<< 29 ||| 0b01011 <<< 24 ||| opt <<< 22 ||| 1 <<< 21 |||
  Rm <<< 16 ||| option <<< 13 ||| imm3 <<< 10 ||| Rn <<< 5 ||| Rd

def ldst (size V opc : Nat) (Rn Rt : Nat) : Nat :=
  size <<< 30 ||| 0b111 <<< 27 ||| V <<< 26 ||| opc <<< 22 ||| Rn <<< 5 ||| Rt

def regOff (size V opc option S Rn Rm Rt : Nat) : Nat :=
  ldst size V opc Rn Rt ||| 1 <<< 21 ||| Rm <<< 16 ||| option <<< 13 ||| S <<< 12 ||| 0b10 <<< 10

def unscaled (size V opc : Nat) (imm9 : Int) (Rn Rt : Nat) : Nat :=
  ldst size V opc Rn Rt ||| (imm9 % 512).toNat <<< 12

def preIdx (size V opc : Nat) (imm9 : Int) (Rn Rt : Nat) : Nat :=
  unscaled size V opc imm9 Rn Rt ||| 0b11 <<< 10

/-! ## Directed cases -/

/-- GPR size and opcode pairs cover byte, 32-bit and 64-bit transfers. -/
def gprForms : List (Nat × Nat) := [(0, 0), (0, 1), (2, 0), (2, 1), (3, 0), (3, 1)]

/-- SIMD and FP size and opcode pairs cover B, H, S, D and Q transfers. -/
def fpForms : List (Nat × Nat) :=
  [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (0, 2), (0, 3)]

def imm9s : List Int := [0, 1, -1, 7, -8, 255, -256]

/-- Offsets that keep SP 16-byte aligned. -/
def spImm9s : List Int := [0, 16, -16, 240, -256]

/-- Destination 31 denotes ZR for CMP and CMN, and SP for 64-bit instructions that preserve flags. -/
private def extendedRegs (sf S : Nat) : List (Nat × Nat × Nat) :=
  let common := [(1, 2, 3), (31, 2, 3), (1, 31, 3), (31, 31, 3), (1, 1, 1)]
  match S, sf with
  | 1, _ => common ++ [(1, 2, 31), (31, 2, 31)]
  | _, 1 => common ++ [(1, 2, 31), (31, 2, 31), (31, 31, 31)]
  | _, _ => common

/-- Exercise both directions of FMOV and the DUP and INS forms that read ZR. -/
private def zeroRegMoves : Array Nat :=
  #[0x9e6703e0, 0x1e2703e0, 0x9eaf03e0,
    0x9e6603ff, 0x1e2603ff, 0x9eae03ff,
    0x4e080fe0, 0x0e040fe0, 0x4e010fe0,
    0x4e181fe0, 0x4e0c1fe0, 0x4e031fe0]

def families : List (String × Array Case) := [
  ("UMADDL/UMULL", Id.run do
    let mut cs := #[]
    for (Rn, Rm, Ra, Rd) in [(1, 2, 3, 4), (31, 2, 3, 4), (1, 31, 3, 4), (1, 2, 31, 4),
                             (1, 2, 3, 31), (1, 2, 3, 3), (1, 2, 3, 1), (1, 1, 1, 1)] do
      for v in [0#64, 1#64, 0x80000000#64, 0xdeadbeefffffffff#64, 0xffffffff00000000#64] do
        for a in [0#64, 0x1ffffffff#64, 0xffffffffffffffff#64] do
          cs := cs.push (umaddl Rn Rm Ra Rd, [(1, v), (2, 0xffffffff#64), (3, a)])
    pure cs),

  ("TBZ/TBNZ", Id.run do
    let mut cs := #[]
    for bit in [0:64] do
      for op in [0:2] do
        let back : Bool := (bit + op) % 2 = 0
        cs := cs.push (tbz bit op 31 back, [])
        for v in [1#64 <<< bit, ~~~(1#64 <<< bit)] do
          cs := cs.push (tbz bit op 5 !back, [(5, v)])
    pure cs),

  ("CSEL/CSINC/CSINV/CSNEG", Id.run do
    let mut cs := #[]
    for (op, op2) in [(0, 0), (0, 1), (1, 0), (1, 1)] do
      for sf in [0:2] do
        for cond in [0:16] do
          for (Rn, Rm, Rd) in [(1, 2, 3), (31, 2, 3), (1, 31, 3), (1, 2, 31), (31, 31, 3),
                               (1, 1, 1)] do
            cs := cs.push (csel sf op op2 cond Rn Rm Rd, [])
    pure cs),

  ("ADD/ADDS/SUB/SUBS (extended register)", Id.run do
    let mut cs := #[]
    for sf in [0:2] do
      for op in [0:2] do
        for S in [0:2] do
          for option in [0:8] do
            for imm3 in [0:5] do
              for (Rn, Rm, Rd) in extendedRegs sf S do
                cs := cs.push (addExt sf op S 0 option imm3 Rn Rm Rd, [])
    pure cs),

  ("LDR/STR/LDRB/STRB (register offset)", Id.run do
    let mut cs := #[]
    for option in [0b010, 0b011, 0b110, 0b111] do
      for S in [0:2] do
        for (size, opc) in gprForms do
          for (Rn, Rm, Rt) in [(1, 2, 3), (31, 2, 3), (1, 31, 3), (1, 2, 31), (31, 31, 31),
                               (1, 2, 2), (1, 2, 1)] do
            cs := cs.push (regOff size 0 opc option S Rn Rm Rt, [])
        for (size, opc) in fpForms do
          for (Rn, Rm, Rt) in [(1, 2, 3), (31, 2, 31), (1, 31, 1)] do
            cs := cs.push (regOff size 1 opc option S Rn Rm Rt, [])

    -- With bit 31 set in the W index, UXTW and SXTW produce different offsets.
    for option in [0b010, 0b110] do
      for S in [0:2] do
        for (size, opc) in gprForms do
          let off : BitVec 64 := if option = 0b010 then 0x80000010#64 else 0xffffffff80000010#64
          let off := off <<< (if S = 1 then size else 0)
          cs := cs.push (regOff size 0 opc option S 1 2 3,
                         [(2, 0xdeadbeef80000010#64), (1, mem_base + 0x100#64 - off)])
    pure cs),

  ("LDUR/STUR/LDURB/STURB", Id.run do
    let mut cs := #[]
    for (size, opc) in gprForms do
      for imm9 in imm9s do
        for (Rn, Rt) in [(1, 3), (31, 3), (1, 31), (31, 31), (1, 1)] do
          cs := cs.push (unscaled size 0 opc imm9 Rn Rt, [])
    pure cs),

  ("LDR/STR/LDRB/STRB (pre-indexed)", Id.run do
    let mut cs := #[]
    for (V, forms) in [(0, gprForms), (1, fpForms)] do
      for (size, opc) in forms do
        -- A GPR transfer must keep `Rt` distinct from the writeback register `Rn`.
        for imm9 in imm9s do
          for (Rn, Rt) in [(1, 3), (1, if V = 1 then 1 else 31)] do
            cs := cs.push (preIdx size V opc imm9 Rn Rt, [])
        for imm9 in spImm9s do
          for Rt in [3, 31] do
            cs := cs.push (preIdx size V opc imm9 31 Rt, [])
    pure cs),

  ("FMOV/DUP/INS (general, register 31 is ZR)", zeroRegMoves.map (·, [])) ]

/-- Reject undefined, constrained unpredictable and unsupported encodings. -/
def rejects : List Nat := [
  -- UMADDL with sf cleared (unallocated), UMSUBL and SMADDL (unmodelled).
  0x1ba20c24, 0x9ba28c24, 0x9b220c24,

  -- Extended ADD/SUB with a shift above 4 or `opt ≠ 0`.
  addExt 1 0 0 0 3 5 1 2 3, addExt 1 0 0 0 3 6 1 2 3, addExt 0 1 1 0 3 7 1 2 3,
  addExt 1 0 0 1 3 0 1 2 3, addExt 1 0 0 2 3 0 1 2 3, addExt 1 0 0 3 3 0 1 2 3,

  -- Conditional select with `S = 1` or `op2 = 1x`.
  csel 1 0 0 0 1 2 3 ||| 1 <<< 29, csel 1 0 2 0 1 2 3, csel 1 1 3 0 1 2 3,

  -- Register offsets with `option<1> = 0` or an invalid SIMD or FP size.
  regOff 3 0 1 0b000 0 1 2 3, regOff 3 0 1 0b001 0 1 2 3, regOff 3 0 0 0b100 0 1 2 3,
  regOff 0 0 1 0b101 1 1 2 3, regOff 0 1 3 0b000 0 1 2 3, regOff 1 1 2 0b011 0 1 2 3,

  -- Pre-indexed transfers with writeback to `Rt` or an invalid SIMD or FP size.
  preIdx 3 0 1 8 1 1, preIdx 3 0 0 8 1 1, preIdx 0 0 1 8 5 5, preIdx 1 1 3 8 1 3,

  -- Unsupported register-offset, unscaled and pre-indexed transfers.
  regOff 1 0 1 0b011 0 1 2 3, regOff 2 0 2 0b011 0 1 2 3, regOff 0 0 2 0b011 0 1 2 3,
  regOff 3 0 2 0b011 0 1 2 3, unscaled 1 0 1 8 1 3, unscaled 2 0 2 8 1 3,
  unscaled 3 0 2 8 1 3, unscaled 0 0 3 8 1 3, preIdx 1 0 1 8 1 3, preIdx 2 0 2 8 1 3 ]

/-- A case passes when the host and model agree and the model reports no error. -/
def runCase (name : String) (c : Case) : IO Bool := do
  let (word, fixed) := c
  let inst := BitVec.ofNat 32 word
  let input := fixed.foldl (fun r (n, v) => { r with gpr := r.gpr.set n v }) (← input_regState inst)
  let machine := machine_to_regState inst (← arm_cosim_test input name)
  let model := run 1 (regState_to_armState input)
  let ok ← regStates_match name input machine (model_to_regState inst model)

  match read_err model with
  | .None => return ok
  | err =>
    IO.println s!"{name}: {decode_raw_inst inst}: model error {repr err}"
    return false

def main : IO UInt32 := do
  let mut accepted := 0
  for w in rejects do
    let inst := BitVec.ofNat 32 w
    if read_err (run 1 (regState_to_armState (← input_regState inst))) == .None then
      IO.println s!"accepted {inst}: {decode_raw_inst inst}"
      accepted := accepted + 1

  let cases := families.foldl (· ++ ·.2) #[]
  let tasks ← cases.mapIdxM fun i c => IO.asTask (runCase s!"directed{i}" c)
  let mut passed := 0
  for t in tasks do
    match ← IO.wait t with
    | .ok true => passed := passed + 1
    | .ok false => pure ()
    | .error e => IO.println s!"[Directed] harness error: {e}"

  let sizes := ", ".intercalate (families.map fun (f, cs) => s!"{f} {cs.size}")
  IO.println s!"[Directed] {passed} of {cases.size} tests passed ({sizes})."
  IO.println s!"[Directed] {rejects.length - accepted} of {rejects.length} \
    unmodelled encodings rejected."
  pure (if passed == cases.size && accepted == 0 then 0 else 1)
