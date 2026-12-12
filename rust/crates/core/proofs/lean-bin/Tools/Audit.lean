import Arm.Exec
import SimplicityBin.Program.Sha256

/-! # Instruction-coverage audit

Runs LNSym's own `fetch_inst` → `decode_raw_inst` → `exec_inst` (via `stepi`) on
every word of every program in `SimplicityBin.Program.Sha256.programs`, from a state
with that program loaded, `pc` at the word, `sp` 16-byte aligned, and distinct
16-byte-aligned values in `x0`–`x30` so base+offset addressing stays in range.
Exits non-zero if any word fails to decode or leaves `StateError` other than
`None` (e.g. `Unimplemented`, `Illegal`): a proof over such a word would rest on
a stub of the model rather than on modelled semantics. Also checks that the
entry of every function in `SimplicityBin.Program.Sha256.all` is a word of the
program it is proved over. Check that the linked program covers the entire section
and that each leaf program agrees with it at every address. The secp256k1
arithmetic routines and rescaling must be contiguous from entry through RET or
the exact branch to the linked multiplier. -/

open BitVec SimplicityBin.Program.Sha256

def auditState (program : Program) (pc : BitVec 64) : ArmState := Id.run do
  let mut s := write_pc pc (set_program ArmState.default program)
  for i in [0:31] do
    s := write_gpr 64 (BitVec.ofNat 5 i) (BitVec.ofNat 64 (0x200000 + 0x1000 * i)) s
  pure (write_gpr 64 31#5 0x800000#64 s)

/-- `none` if the word at `pc` decodes and steps without error, else the reason. -/
def check (program : Program) (pc : BitVec 64) (word : BitVec 32) : Option String :=
  match decode_raw_inst word with
  | none => some "does not decode"
  | some _ =>
    match read_err (stepi (auditState program pc)) with
    | .None => none
    | e => some s!"{repr e}"

def main : IO UInt32 := do
  let mut words := 0
  let mut failures := 0
  unless text_program.size * 4 == text_size do
    IO.eprintln "FAIL linked program size differs from .text"
    return 1
  for i in [0:text_program.size] do
    let pc := text_base + BitVec.ofNat 64 (4 * i)
    if (text_program.find? pc).isNone then
      IO.eprintln s!"FAIL missing .text word at 0x{pc.toHex}"
      failures := failures + 1
  let mut secpRoutines := 0
  let functions := SimplicityBin.Program.Sha256.all
  for (sym, entry, program) in functions do
    if program.find? entry |>.isNone then
      IO.eprintln s!"FAIL {sym}: entry {entry.toHex} is not in its program"
      failures := failures + 1
    if sym.startsWith "r4s_fe_" || sym.startsWith "r4s_scalar_" ||
        entry == entry_scalar_multiply || entry == entry_r4s_gej_rescale then
      secpRoutines := secpRoutines + 1
      let target := if entry == entry_r4s_fe_multiply_beta || entry == entry_r4s_gej_rescale then
          some entry_r4s_fe_multiply
        else if entry == entry_r4s_scalar_multiply_lambda || entry == entry_r4s_scalar_square then
          some entry_r4s_scalar_multiply
        else none
      let next := functions.foldl (fun a f => if entry < f.2.1 then min a f.2.1 else a)
        (text_base + BitVec.ofNat 64 text_size)
      let count := (next - entry).toNat / 4
      for i in [0:count] do
        let pc := entry + BitVec.ofNat 64 (4 * i)
        let word := program.find? pc
        -- All four tail calls must branch to the intended multiplier.
        let last := match target with
          | none => 0xd65f03c0#32
          | some dst => 0x14000000#32 ||| setWidth 32 (setWidth 26 ((dst - pc) >>> 2))
        if word.isNone || (if i + 1 == count then word != some last else word == some 0xd65f03c0#32) then
          IO.eprintln s!"FAIL {sym}: unexpected instruction boundary at 0x{pc.toHex}"
          failures := failures + 1
      if (sym == "r4s_fe_multiply" || sym == "r4s_fe_square") && count != 194 then
        IO.eprintln s!"FAIL {sym}: expected 194 instructions"
        failures := failures + 1
      IO.println s!"{sym}: {count} instructions"
  unless secpRoutines == 17 do
    IO.eprintln s!"FAIL expected seventeen secp256k1 routines, found {secpRoutines}"
    failures := failures + 1
  for (name, program) in SimplicityBin.Program.Sha256.programs do
    for (pc, word) in program do
      words := words + 1
      unless text_program.find? pc == some word do
        IO.eprintln s!"FAIL {name} disagrees with .text at 0x{pc.toHex}"
        failures := failures + 1
      match check program pc word with
      | none => IO.println s!"OK   {name} 0x{pc.toHex} 0x{word.toHex}"
      | some why =>
        IO.eprintln s!"FAIL {name} 0x{pc.toHex} 0x{word.toHex}: {why}"
        failures := failures + 1
  let n := SimplicityBin.Program.Sha256.all.length
  let p := SimplicityBin.Program.Sha256.programs.length
  if failures == 0 then
    IO.println s!"audit passed: {words} words in {p} programs ({n} functions, {text_program.size} linked words) decode and execute"
    return 0
  IO.eprintln s!"audit failed: {failures} problems in {words} words"
  return 1
