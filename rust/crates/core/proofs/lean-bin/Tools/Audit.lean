import Arm.Exec

import SimplicityBin.Program.Sha256

/-! # Instruction-coverage audit

For each linked word, LNSym fetches, decodes and executes one instruction at its actual address.
Distinct aligned values in x0–x30 and a 16-byte aligned SP keep address calculations in range.
The audit rejects decode and execution errors, holes in the text section and mismatches with leaf programs.
Each checked secp256k1 routine must end at its return or its designated tail branch. -/

open BitVec SimplicityBin.Program.Sha256

def auditState (program : Program) (pc : BitVec 64) : ArmState := Id.run do
  let mut s := write_pc pc (set_program ArmState.default program)
  for i in [0:31] do
    s := write_gpr 64 (BitVec.ofNat 5 i) (BitVec.ofNat 64 (0x200000 + 0x1000 * i)) s
  pure (write_gpr 64 31#5 0x800000#64 s)

/-- Report the first error in decoding or executing the word at `pc`. -/
def check (program : Program) (pc : BitVec 64) (word : BitVec 32) : Option String :=
  match decode_raw_inst word with
  | none => some "does not decode"
  | some _ => match read_err (stepi (auditState program pc)) with
    | .None => none
    | e => some (reprStr e)

private def ret : BitVec 32 := 0xd65f03c0#32

/-- Only these four wrappers end in a branch to a multiplier. -/
private def tailCalls : List (BitVec 64 × BitVec 64) :=
  [(entry_r4s_fe_multiply_beta, entry_r4s_fe_multiply),
   (entry_r4s_gej_rescale, entry_r4s_fe_multiply),
   (entry_r4s_scalar_multiply_lambda, entry_r4s_scalar_multiply),
   (entry_r4s_scalar_square, entry_r4s_scalar_multiply)]

private def lastWord (entry pc : BitVec 64) : BitVec 32 :=
  match tailCalls.lookup entry with
  | none => ret
  | some dst => 0x14000000#32 ||| setWidth 32 (setWidth 26 ((dst - pc) >>> 2))

private def auditRoutine (sym : String) (entry : BitVec 64) (program : Program) : IO Nat := do
  let stop := SimplicityBin.Program.Sha256.all.foldl (fun stop (_, addr, _) =>
    if entry < addr then min stop addr else stop) (text_base + BitVec.ofNat 64 text_size)
  let count := (stop - entry).toNat / 4
  let mut failures := 0

  for i in [0:count] do
    let pc := entry + BitVec.ofNat 64 (4 * i)
    let valid := match program.find? pc with
      | none => false
      | some word => if i + 1 == count then word == lastWord entry pc else word != ret
    unless valid do
      IO.eprintln s!"FAIL {sym}: unexpected instruction boundary at 0x{pc.toHex}"
      failures := failures + 1

  if (sym == "r4s_fe_multiply" || sym == "r4s_fe_square") && count != 194 then
    IO.eprintln s!"FAIL {sym}: expected 194 instructions"
    failures := failures + 1
  IO.println s!"{sym}: {count} instructions"
  return failures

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
    if (program.find? entry).isNone then
      IO.eprintln s!"FAIL {sym}: entry {entry.toHex} is not in its program"
      failures := failures + 1
    if sym.startsWith "r4s_fe_" || sym.startsWith "r4s_scalar_" ||
        entry == entry_scalar_multiply || entry == entry_r4s_gej_rescale then
      secpRoutines := secpRoutines + 1
      failures := failures + (← auditRoutine sym entry program)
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

  let n := functions.length
  let p := SimplicityBin.Program.Sha256.programs.length
  if failures == 0 then
    IO.println s!"audit passed: {words} words in {p} programs ({n} functions, {text_program.size} linked words) decode and execute"
    return 0
  IO.eprintln s!"audit failed: {failures} problems in {words} words"
  return 1
