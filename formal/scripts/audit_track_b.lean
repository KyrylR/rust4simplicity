import SimplicityBin

/-! Audit every kernel constant from `SimplicityBin.*` and `SimplicityCore.Spec.*`.
Reject axioms and opaque definitions.
Verify every reachable axiom is in `[propext, Classical.choice, Quot.sound]`.
Verify all 163 required Track B theorems are present and report their axiom usage.
Print `IMPORTED:<mod>` lines for the caller's orphan-module check. -/

open Lean Elab Command

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Read dependencies from checked expressions, including theorem and opaque bodies. -/
private def dependencies (info : ConstantInfo) : Array Name := Id.run do
  let mut deps := info.type.getUsedConstants
  if let some value := info.value? (allowOpaque := true) then
    deps := deps ++ value.getUsedConstants

  match info with
  | .inductInfo i => deps := deps ++ i.all.toArray ++ i.ctors.toArray
  | .ctorInfo c => deps := deps.push c.induct
  | .recInfo r =>
    deps := deps ++ r.all.toArray
    for rule in r.rules do
      deps := (deps.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()

  return deps

/-- All 163 Track B theorems required to remain checked and reachable. -/
private def requiredTheorems : List Name :=
  [ -- SHA256
    ``SimplicityBin.SHA256.ch_machine_code_correct,
    ``SimplicityBin.SHA256.maj_machine_code_correct,
    ``SimplicityBin.SHA256.bsig0_machine_code_correct,
    ``SimplicityBin.SHA256.bsig1_machine_code_correct,
    ``SimplicityBin.SHA256.ssig0_machine_code_correct,
    ``SimplicityBin.SHA256.ssig1_machine_code_correct,
    ``SimplicityBin.SHA256.round_machine_code_correct,
    ``SimplicityBin.SHA256.compress_machine_code_correct,
    ``SimplicityBin.SHA256.ch_pre_satisfiable,
    ``SimplicityBin.SHA256.maj_pre_satisfiable,
    ``SimplicityBin.SHA256.bsig0_pre_satisfiable,
    ``SimplicityBin.SHA256.bsig1_pre_satisfiable,
    ``SimplicityBin.SHA256.ssig0_pre_satisfiable,
    ``SimplicityBin.SHA256.ssig1_pre_satisfiable,
    ``SimplicityBin.SHA256.round_pre_satisfiable,
    ``SimplicityBin.SHA256.compress_pre_satisfiable,
    ``SimplicityBin.SHA256.compress_2x32_into_correct,
    ``SimplicityBin.SHA256.compress_half_into_correct,
    ``SimplicityBin.SHA256.r4s_compress_2x32_correct,
    ``SimplicityBin.SHA256.r4s_compress_half_correct,
    ``SimplicityBin.SHA256.r4s_tmr_sum_correct,
    ``SimplicityBin.SHA256.r4s_tmr_prod_correct,
    ``SimplicityBin.SHA256.r4s_cmr_comp_correct,
    ``SimplicityBin.SHA256.r4s_cmr_injl_correct,
    ``SimplicityBin.SHA256.r4s_ihr_finalize_correct,
    ``SimplicityBin.SHA256.r4s_amr_comp_correct,
    ``SimplicityBin.SHA256.r4s_tmr_sum_typeRoot,
    ``SimplicityBin.SHA256.r4s_tmr_prod_typeRoot,
    ``SimplicityBin.SHA256.r4s_cmr_comp_cmr,
    ``SimplicityBin.SHA256.r4s_cmr_injl_cmr,
    ``SimplicityBin.SHA256.r4s_ihr_finalize_ihr,
    ``SimplicityBin.SHA256.r4s_amr_comp_amr,
    ``SimplicityBin.SHA256.r4s_compress_2x32_pre_satisfiable,
    ``SimplicityBin.SHA256.r4s_compress_half_pre_satisfiable,
    ``SimplicityBin.SHA256.r4s_tmr_sum_pre_satisfiable,
    ``SimplicityBin.SHA256.r4s_tmr_prod_pre_satisfiable,
    ``SimplicityBin.SHA256.r4s_cmr_comp_pre_satisfiable,
    ``SimplicityBin.SHA256.r4s_cmr_injl_pre_satisfiable,
    ``SimplicityBin.SHA256.r4s_ihr_finalize_pre_satisfiable,
    ``SimplicityBin.SHA256.r4s_amr_comp_pre_satisfiable,
    -- Types
    ``SimplicityBin.Types.r4s_ty_bit_width_ok,
    ``SimplicityBin.Types.r4s_ty_bit_width_oob,
    ``SimplicityBin.Types.r4s_ty_pad_left_ok,
    ``SimplicityBin.Types.r4s_ty_pad_left_oob,
    ``SimplicityBin.Types.r4s_ty_pad_right_ok,
    ``SimplicityBin.Types.r4s_ty_pad_right_oob,
    ``SimplicityBin.Types.r4s_ty_bit_width_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_bit_width_oob_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_pad_left_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_pad_left_oob_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_pad_right_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_bit_width_invalid_tag,
    ``SimplicityBin.Types.r4s_ty_pad_left_invalid_tag,
    ``SimplicityBin.Types.r4s_ty_pad_left_not_sum,
    ``SimplicityBin.Types.r4s_ty_pad_left_invalid_child,
    ``SimplicityBin.Types.r4s_ty_pad_right_invalid_tag,
    ``SimplicityBin.Types.r4s_ty_pad_right_not_sum,
    ``SimplicityBin.Types.r4s_ty_pad_right_invalid_child,
    ``SimplicityBin.Types.r4s_ty_bit_width_invalid_tag_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_pad_left_invalid_tag_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_pad_left_not_sum_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_pad_left_invalid_child_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_pad_right_invalid_tag_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_pad_right_not_sum_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_pad_right_invalid_child_pre_satisfiable,
    ``SimplicityBin.Types.r4s_ty_pad_right_oob_pre_satisfiable,
    -- CoreJets
    ``SimplicityBin.CoreJets.r4s_jet_and_32_correct,
    ``SimplicityBin.CoreJets.r4s_jet_or_32_correct,
    ``SimplicityBin.CoreJets.r4s_jet_xor_32_correct,
    ``SimplicityBin.CoreJets.r4s_jet_ch_32_correct,
    ``SimplicityBin.CoreJets.r4s_jet_maj_32_correct,
    ``SimplicityBin.CoreJets.r4s_jet_eq_32_correct,
    ``SimplicityBin.CoreJets.r4s_jet_verify_correct,
    ``SimplicityBin.CoreJets.r4s_jet_add_32_correct,
    ``SimplicityBin.CoreJets.r4s_jet_full_add_32_correct,
    ``SimplicityBin.CoreJets.r4s_jet_sha_256_iv_correct,
    ``SimplicityBin.CoreJets.r4s_jet_sha_256_block_correct,
    ``SimplicityBin.CoreJets.r4s_jet_verify_pre_satisfiable,
    ``SimplicityBin.CoreJets.r4s_jet_add_32_pre_satisfiable,
    ``SimplicityBin.CoreJets.r4s_jet_eq_32_pre_satisfiable,
    ``SimplicityBin.CoreJets.r4s_jet_and_32_pre_satisfiable,
    ``SimplicityBin.CoreJets.r4s_jet_or_32_pre_satisfiable,
    ``SimplicityBin.CoreJets.r4s_jet_xor_32_pre_satisfiable,
    ``SimplicityBin.CoreJets.r4s_jet_full_add_32_pre_satisfiable,
    ``SimplicityBin.CoreJets.r4s_jet_ch_32_pre_satisfiable,
    ``SimplicityBin.CoreJets.r4s_jet_maj_32_pre_satisfiable,
    ``SimplicityBin.CoreJets.r4s_jet_sha_256_iv_pre_satisfiable,
    ``SimplicityBin.CoreJets.r4s_jet_sha_256_block_pre_satisfiable,
    -- BitMachinePrims
    ``SimplicityBin.BitMachinePrims.r4s_get_bit_ok,
    ``SimplicityBin.BitMachinePrims.r4s_get_bit_oob,
    ``SimplicityBin.BitMachinePrims.r4s_set_bit_ok,
    ``SimplicityBin.BitMachinePrims.r4s_set_bit_oob,
    ``SimplicityBin.BitMachinePrims.r4s_is_consensus_cost_valid_correct,
    ``SimplicityBin.BitMachinePrims.r4s_total_frames_ok,
    ``SimplicityBin.BitMachinePrims.r4s_total_frames_overflow,
    ``SimplicityBin.BitMachinePrims.r4s_total_cells_ok,
    ``SimplicityBin.BitMachinePrims.r4s_total_cells_oob,
    ``SimplicityBin.BitMachinePrims.r4s_total_cells_overflow,
    ``SimplicityBin.BitMachinePrims.r4s_total_cells_invalid_type,
    ``SimplicityBin.BitMachinePrims.r4s_get_bit_pre_satisfiable,
    ``SimplicityBin.BitMachinePrims.r4s_set_bit_pre_satisfiable,
    ``SimplicityBin.BitMachinePrims.r4s_get_bit_oob_pre_satisfiable,
    ``SimplicityBin.BitMachinePrims.r4s_set_bit_oob_pre_satisfiable,
    ``SimplicityBin.BitMachinePrims.r4s_is_consensus_cost_valid_pre_satisfiable,
    ``SimplicityBin.BitMachinePrims.r4s_total_frames_pre_satisfiable,
    ``SimplicityBin.BitMachinePrims.r4s_total_frames_overflow_pre_satisfiable,
    ``SimplicityBin.BitMachinePrims.r4s_total_cells_pre_satisfiable,
    ``SimplicityBin.BitMachinePrims.r4s_total_cells_overflow_pre_satisfiable,
    ``SimplicityBin.BitMachinePrims.r4s_total_cells_oob_pre_satisfiable,
    ``SimplicityBin.BitMachinePrims.r4s_total_cells_width_overflow_pre_satisfiable,
    ``SimplicityBin.BitMachinePrims.r4s_total_cells_invalid_type_pre_satisfiable,
    -- Secp256k1Arith
    ``SimplicityBin.Secp256k1Arith.WordResult.preserved,
    ``SimplicityBin.Secp256k1Arith.exclusive_pre_satisfiable,
    ``SimplicityBin.Secp256k1Arith.r4s_fe_normalize_correct,
    ``SimplicityBin.Secp256k1Arith.r4s_fe_negate_correct,
    ``SimplicityBin.Secp256k1Arith.r4s_fe_add_correct,
    ``SimplicityBin.Secp256k1Arith.r4s_fe_is_zero_correct,
    ``SimplicityBin.Secp256k1Arith.r4s_fe_is_odd_correct,
    ``SimplicityBin.Secp256k1Arith.r4s_scalar_normalize_correct,
    ``SimplicityBin.Secp256k1Arith.r4s_scalar_negate_correct,
    ``SimplicityBin.Secp256k1Arith.r4s_scalar_add_correct,
    ``SimplicityBin.Secp256k1Arith.r4s_scalar_is_zero_correct,
    ``SimplicityBin.Secp256k1Arith.r4s_fe_normalize_pre_satisfiable,
    ``SimplicityBin.Secp256k1Arith.r4s_fe_negate_pre_satisfiable,
    ``SimplicityBin.Secp256k1Arith.r4s_fe_add_pre_satisfiable,
    ``SimplicityBin.Secp256k1Arith.r4s_fe_is_zero_pre_satisfiable,
    ``SimplicityBin.Secp256k1Arith.r4s_fe_is_odd_pre_satisfiable,
    ``SimplicityBin.Secp256k1Arith.r4s_scalar_normalize_pre_satisfiable,
    ``SimplicityBin.Secp256k1Arith.r4s_scalar_negate_pre_satisfiable,
    ``SimplicityBin.Secp256k1Arith.r4s_scalar_add_pre_satisfiable,
    ``SimplicityBin.Secp256k1Arith.r4s_scalar_is_zero_pre_satisfiable,
    -- Secp256k1Mul
    ``SimplicityBin.Secp256k1Mul.r4s_fe_multiply_correct,
    ``SimplicityBin.Secp256k1Mul.r4s_fe_square_correct,
    ``SimplicityBin.Secp256k1Mul.r4s_fe_multiply_pre_satisfiable,
    ``SimplicityBin.Secp256k1Mul.r4s_fe_square_pre_satisfiable,
    -- Secp256k1ScalarMul
    ``SimplicityBin.Secp256k1ScalarMul.scalar_multiply_correct,
    ``SimplicityBin.Secp256k1ScalarMul.r4s_fe_multiply_beta_correct,
    ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_multiply_correct,
    ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_square_correct,
    ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_multiply_lambda_correct,
    ``SimplicityBin.Secp256k1ScalarMul.r4s_fe_multiply_beta_pre_satisfiable,
    ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_multiply_pre_satisfiable,
    ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_square_pre_satisfiable,
    ``SimplicityBin.Secp256k1ScalarMul.r4s_scalar_multiply_lambda_pre_satisfiable,
    -- Secp256k1Rescale
    ``SimplicityBin.Secp256k1Rescale.r4s_gej_rescale_correct,
    ``SimplicityBin.Secp256k1Rescale.r4s_gej_rescale_pre_satisfiable,
    -- Secp256k1Curve
    ``SimplicityBin.Secp256k1Curve.r4s_gej_is_infinity_correct,
    ``SimplicityBin.Secp256k1Curve.r4s_gej_negate_correct,
    ``SimplicityBin.Secp256k1Curve.r4s_ge_is_on_curve_correct,
    ``SimplicityBin.Secp256k1Curve.r4s_gej_double_correct,
    ``SimplicityBin.Secp256k1Curve.r4s_gej_is_infinity_pre_satisfiable,
    ``SimplicityBin.Secp256k1Curve.r4s_gej_negate_pre_satisfiable,
    ``SimplicityBin.Secp256k1Curve.r4s_ge_is_on_curve_pre_satisfiable,
    ``SimplicityBin.Secp256k1Curve.r4s_gej_double_pre_satisfiable,
    -- Secp256k1Add
    ``SimplicityBin.Secp256k1Add.r4s_gej_add_correct,
    ``SimplicityBin.Secp256k1Add.r4s_gej_add_ge_correct,
    ``SimplicityBin.Secp256k1Add.r4s_gej_equiv_correct,
    ``SimplicityBin.Secp256k1Add.r4s_gej_ge_equiv_correct,
    ``SimplicityBin.Secp256k1Add.r4s_gej_add_pre_satisfiable,
    ``SimplicityBin.Secp256k1Add.r4s_gej_add_ge_pre_satisfiable,
    ``SimplicityBin.Secp256k1Add.r4s_gej_equiv_pre_satisfiable,
    ``SimplicityBin.Secp256k1Add.r4s_gej_ge_equiv_pre_satisfiable,
    ``SimplicityBin.Secp256k1Add.all_branches ]

run_cmd do
  let env := (← getEnv).setExporting false
  let kernel := env.toKernelEnv

  let mut roots := []
  for (c, info) in kernel.constants.toList do
    let some idx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`SimplicityBin).isPrefixOf m || (`SimplicityCore.Spec).isPrefixOf m do continue
    match info with
    | .axiomInfo _ => throwError "{m}: forbidden axiom {c}"
    | .opaqueInfo _ => throwError "{m}: forbidden opaque {c}"
    | _ => roots := c :: roots

  -- Visit each declaration once. Keep reverse edges for the per-theorem reports.
  let mut seen : Std.HashSet Name := {}
  let mut users : Std.HashMap Name (List Name) := {}
  let mut todo := roots
  while let c :: rest := todo do
    todo := rest
    if seen.contains c then continue
    seen := seen.insert c
    let some info := kernel.find? c | throwError "missing declaration {c}"
    if info matches .axiomInfo _ then
      unless allowedAxioms.contains c do
        throwError "forbidden reachable axiom {c}"
    for dep in dependencies info do
      users := users.alter dep fun cs => some (c :: cs.getD [])
      todo := dep :: todo

  let mut dependents : Array (Name × Std.HashSet Name) := #[]
  for a in allowedAxioms do
    let mut reached : Std.HashSet Name := {}
    todo := [a]
    while let c :: rest := todo do
      todo := rest
      if reached.contains c then continue
      reached := reached.insert c
      todo := users.getD c [] ++ todo
    dependents := dependents.push (a, reached)

  let axioms := allowedAxioms.filter seen.contains
  IO.println s!"kernel audit passed: {roots.length} constants, {seen.size} reachable declarations, axioms {axioms} ⊆ {allowedAxioms}"

  for c in requiredTheorems do
    unless seen.contains c do
      throwError "missing Track B theorem {c}"
    let used := dependents.filterMap fun (a, cs) => if cs.contains c then some a else none
    IO.println s!"{c}: {used}"

  for m in env.header.moduleNames do
    if (`SimplicityBin).isPrefixOf m then
      IO.println s!"IMPORTED:{m}"
