/- Exact shared-Z tables and multiplication, including off-curve intermediates. -/
import SimplicityCore.Verification.Secp256k1Digits

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open Simplicity
open Simplicity.Secp hiding cube decompress swu ecmult wnaf challenge

namespace SimplicityCore.Verification.Jets.Secp

open simplicity_core jets.secp256k1_arith jets.secp256k1_curve

abbrev Tbl := Array Aff 8#usize
abbrev Ratios := Array Limbs 8#usize
def Good (t : Tbl) := ∀ p ∈ t.val, Reduced (xy p)

private theorem Good.set {t : Tbl} (h : Good t) (i : Std.Usize) {p : Aff}
    (hp : Reduced (xy p)) : Good (t.set i p) := by
  intro q hq
  rw [Array.set_val_eq] at hq
  rcases List.mem_or_eq_of_mem_set hq with hm | rfl
  · exact h _ hm
  · exact hp

private def build (d p : Aff) (z : Limbs) (t : Tbl) (rs : Ratios) (i : Nat) :=
  let a := buildTable (xy d) (xy p,limbsVal z) (t.val.map xy) (rs.val.map limbsVal) i
  (a.1.2, a.2)

private theorem build_spec (d p : Aff) (z : Limbs) (t : Tbl) (rs : Ratios)
    (hd : Reduced (xy d)) (hp : Reduced (xy p)) (ht : Good t) :
    odd_multiples_loop0 d p z t rs 1#usize ⦃ fun (a,u,r) =>
      Good u ∧ (limbsVal a, u.val.map xy, r.val.map limbsVal) = build d p z t rs 1 ⦄ := by
  unfold odd_multiples_loop0
  apply loop.spec_decr_nat (measure := fun (_,_,_,_,i) => 8 - i.val)
    (inv := fun (q,w,u,r,i) => Reduced (xy q) ∧ Good u ∧
      build d q w u r i.val = build d p z t rs 1)
  · rintro ⟨q,w,u,r,i⟩ ⟨hq,hu,ih⟩
    dsimp only at ih ⊢
    unfold odd_multiples_loop0.body
    split
    · rename_i hi
      change i.val < 8 at hi
      obtain ⟨⟨k,⟨b,c⟩⟩, hk, ek⟩ := WP.spec_imp_exists (add_ex_spec (q,w) (d,ONE) hq hd)
      have hb := add_reduced (a := xyz (q,w)) (b := xyz (d,ONE)) hq hd
      rw [← ek] at hb
      obtain ⟨j,hj,ej⟩ := usize_add_ok (x := i) (y := 1#usize)
        (usize_small_le_max (by change i.val + 1 ≤ _; omega))
      change j.val = i.val + 1 at ej
      simp only [hk, bind_tc_ok, uncurry, hj, array_update_eq r i _ hi, array_update_eq u i _ hi, WP.spec_ok]
      refine ⟨⟨hb, hu.set i hb, ?_⟩, by omega⟩
      rw [← ih]
      simp only [build, ej, Array.set_val_eq, List.map_set]
      simp only [xyz, one_val] at ek
      rw [buildTable.eq_1 (xy d) (xy q,limbsVal w), if_pos hi]
      simp only [gejGeAddEx, ← ek]
    · rename_i hi
      change ¬ i.val < 8 at hi
      rw [WP.spec_ok]
      refine ⟨hu, ?_⟩
      rw [← ih, build, buildTable, if_neg hi]
  · exact ⟨hp,ht,rfl⟩

private theorem get_map {α β : Type} {n : Std.Usize} (v : Array α n)
    (f : α → β) (d : β) (i : Nat) (h : i < n.val) :
    (v.val.map f).getD i d = f (v.val[i]'(by rw [v.property]; exact h)) := by
  simp [List.getD, List.getElem?_eq_getElem (by rw [v.property]; exact h : i < v.val.length)]

private theorem suffix_spec (t : Tbl) (rs : Ratios) (ht : Good t) :
    odd_multiples_loop1 t rs ONE 7#usize ⦃ fun u => Good u ∧
      u.val.map xy = shareZ (rs.val.map limbsVal) (t.val.map xy) 1 7 ⦄ := by
  unfold odd_multiples_loop1
  apply loop.spec_decr_nat (measure := fun (_,_,i) => i.val)
    (inv := fun (u,c,i) => i.val < 8 ∧ Good u ∧
      shareZ (rs.val.map limbsVal) (u.val.map xy) (limbsVal c) i.val =
        shareZ (rs.val.map limbsVal) (t.val.map xy) 1 7)
  · rintro ⟨u,c,i⟩ ⟨hi,hu,ih⟩
    dsimp only at hi ih ⊢
    unfold odd_multiples_loop1.body
    split
    · rename_i h
      change 0 < i.val at h
      have sub : ∃ j, i - 1#usize = ok j ∧ j.val = i.val - 1 :=
        WP.spec_imp_exists (by step as ⟨j,hj⟩; exact hj)
      obtain ⟨j,hj,ej⟩ := sub
      have hj8 : j.val < (8#usize).val := by change j.val < 8; omega
      let a := rs.val[i.val]'(by rw [rs.property]; exact hi)
      let p := u.val[j.val]'(by rw [u.property]; exact hj8)
      obtain ⟨w,hw,ew⟩ := WP.spec_imp_exists (mul_spec c a)
      obtain ⟨q,hq,eq⟩ := WP.spec_imp_exists (scale_spec p w)
      unfold a at hw
      unfold p at hq
      simp only [array_index_eq rs i hi, array_index_eq u j hj8, bind_tc_ok, hj,
        hw, hq, array_update_eq u j _ hj8, WP.spec_ok]
      refine ⟨⟨hj8, hu.set j (by rw [eq]; exact (hu p (List.getElem_mem _)).scaleXY _), ?_⟩,
        by omega⟩
      rw [← ih, show i.val = j.val+1 by omega, shareZ, get_map u _ _ _ hj8,
        ← show i.val = j.val+1 by omega, get_map rs _ _ _ hi, Array.set_val_eq, List.map_set, eq, ew]
    · rename_i h
      change ¬ 0 < i.val at h
      rw [show i.val = 0 by omega, shareZ] at ih
      exact (WP.spec_ok _).mpr ⟨hu,ih⟩
  · exact ⟨by decide,ht,by rw [one_val]; rfl⟩

theorem odd_spec (a : Jacobian) (ha : Reduced (xy a.1)) :
    odd_multiples a ⦃ fun (t,z) =>
      Good t ∧ (t.val.map xy,limbsVal z) = oddMultiples (xyz a) ⦄ := by
  rcases a with ⟨p,z⟩
  obtain ⟨⟨d,c⟩,hd,ed⟩ := WP.spec_imp_exists (double_spec (p,z))
  have hd' := double_reduced (xyz (p,z))
  rw [← ed] at hd'
  obtain ⟨q,hq,eq⟩ := WP.spec_imp_exists (scale_spec p c)
  have hq' : Reduced (xy q) := eq.symm ▸ ha.scaleXY _
  obtain ⟨⟨v,t,r⟩,hb,ht,et⟩ := WP.spec_imp_exists (build_spec d q z
    (Array.repeat 8#usize q) (Array.repeat 8#usize ZERO) hd' hq' (by
      intro x hx; have := (List.mem_replicate.mp hx).2; exact this.symm ▸ hq'))
  obtain ⟨u,hu,hg,eu⟩ := WP.spec_imp_exists (suffix_spec t r ht)
  obtain ⟨w,hw,ew⟩ := WP.spec_imp_exists (mul_spec v c)
  simp only [odd_multiples,hd,hq,hb,hu,hw,bind_tc_ok,uncurry,WP.spec_ok]
  refine ⟨hg,?_⟩
  obtain ⟨ev,et,er⟩ := Prod.mk.inj et |>.imp_right Prod.mk.inj
  simp only [eu, ew, ev, et, er, Array.repeat, List.map_replicate,
    zero_val, oddMultiples, ← ed]
  simp only [xyz, eq, show (8#usize).val = 8 by rfl]

theorem digit_spec (r : Jacobian) (d : Std.U16 × Bool) (t : Tbl) (lam : Bool)
    (hr : Reduced (xy r.1)) (ht : Good t) :
    add_digit r d t lam ⦃ fun j => Reduced (xy j.1) ∧
      xyz j = addDigit (xyz r) (digitPair d) (t.val.map xy) lam ⦄ := by
  rcases d with ⟨m,neg⟩
  obtain ⟨i,hi,ei⟩ := UScalar.div_spec m (y := 2#u16) (by decide)
  let k := UScalar.cast .Usize i
  have ek : k.val = m.val / 2 := by
    exact (U16.cast_Usize_val_eq i).trans ei
  have hm : m = 0#u16 ↔ m.val = 0 := ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩
  simp only [add_digit, uncurry, hi, bind_tc_ok, lift, hm, digitPair, addDigit]
  split
  · rename_i h
    rw [if_pos (.inl h)]
    exact (WP.spec_ok _).mpr ⟨hr,rfl⟩
  rename_i hn
  split
  · rename_i h
    rw [if_pos (.inr (show m.val / 2 ≥ 8 by rw [← ek]; exact h))]
    exact (WP.spec_ok _).mpr ⟨hr,rfl⟩
  rename_i h
  have hk : k.val < (8#usize).val := lt_of_not_ge h
  rw [if_neg (not_or.mpr ⟨hn,by rw [← ek]; exact h⟩), ← ek, get_map t _ _ _ hk,
    array_index_eq t k hk, bind_tc_ok]
  have hp := ht _ (List.getElem_mem (l := t.val) (n := k.val) (by rw [t.property]; exact hk))
  generalize t.val[k.val]'(by rw [t.property]; exact hk) = p at hp ⊢
  rcases p with ⟨x,y⟩
  obtain ⟨a,ha,ea⟩ := mul_mod_refines fieldMod x BETA
  obtain ⟨b,hb,eb⟩ := neg_refines fieldMod y P (by decide +kernel)
  change fe_multiply_beta x = ok a at ha
  change fe_negate y = ok b at hb
  rw [show limbsVal BETA = secpBeta by decide +kernel] at ea
  change limbsVal a = feMulBeta (limbsVal x) at ea
  change limbsVal b = feNeg (limbsVal y) at eb
  have go (u v : Limbs) (hu : limbsVal u < secpP) (hv : limbsVal v < secpP) :
      mixed_add r (u,v) ⦃ fun j => Reduced (xy j.1) ∧ xyz j =
        gejGeAdd (xyz r) (limbsVal u,limbsVal v) ⦄ := by
    obtain ⟨j, hj, ej⟩ := WP.spec_imp_exists (mixed_spec r (u,v) hr ⟨hu,hv⟩)
    rw [hj,WP.spec_ok]
    exact ⟨show Reduced (xyz j).1 by rw [ej]; exact add_reduced (b := (xy (u,v),1)) hr ⟨hu,hv⟩,ej⟩
  have ax : limbsVal a < secpP := by rw [ea]; exact reduced_norm _
  have by' : limbsVal b < secpP := by rw [eb]; exact reduced_norm _
  rcases lam with _|_ <;> rcases neg with _|_ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ha, hb, bind_tc_ok, xy, ← ea, ← eb]
  · exact go x y hp.1 hp.2
  · exact go x b hp.1 by'
  · exact go a y ax hp.2
  · exact go a b ax by'

private theorem small_spec (m : Std.U16) (p : Aff) (hp : Reduced (xy p)) :
    add_generator_loop m p INFINITY 14#u32 ⦃ fun q =>
      Reduced (xy q.1) ∧ xyz q = smallMul m.val (xy p) gejInfinity 14 ⦄ := by
  unfold add_generator_loop
  apply loop.spec_decr_nat (measure := fun (_,i) => i.val)
    (inv := fun (q,i) => i.val ≤ 14 ∧ Reduced (xy q.1) ∧
      smallMul m.val (xy p) (xyz q) i.val = smallMul m.val (xy p) gejInfinity 14)
  · rintro ⟨q,i⟩ ⟨hi,hq,ih⟩
    dsimp only at hi hq ih ⊢
    unfold add_generator_loop.body
    split
    · rename_i h
      change 0 < i.val at h
      obtain ⟨j,hj,ej⟩ := u32_sub_ok (x := i) (y := 1#u32) h
      change j.val = i.val - 1 at ej
      obtain ⟨a,ha,ea⟩ := WP.spec_imp_exists (double_spec q)
      have ar : Reduced (xyz a).1 := by rw [ea]; exact double_reduced _
      have sh : m >>> j = ok ⟨m.bv.ushiftRight j.val⟩ := by
        show UScalar.shiftRight_UScalar _ j = _
        unfold UScalar.shiftRight_UScalar UScalar.shiftRight
        simp [UScalarTy.numBits, show j.val < 16 by omega]
      have bit : ((⟨m.bv.ushiftRight j.val⟩ : Std.U16) &&& 1#u16) = 0#u16 ↔
          m.val / 2^j.val % 2 = 0 := by
        rw [show ∀ x : Std.U16, x = 0#u16 ↔ x.val = 0 from
          fun x => ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h⟩]
        change ((m.bv >>> j.val) &&& 1#16).toNat = 0 ↔ _
        rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
          show (1#16).toNat = 2^1-1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
        rfl
      rw [show i.val = j.val+1 by omega, smallMul, ← ea] at ih
      simp only [hj, ha, sh, bind_tc_ok, lift, bne_iff_ne, ne_eq, bit]
      split
      · rename_i hbit
        obtain ⟨b,hb,eb⟩ := WP.spec_imp_exists (mixed_spec a p ar hp)
        have br : Reduced (xyz b).1 := by rw [eb]; exact add_reduced (b := (xy p,1)) ar hp
        rw [if_neg hbit, ← eb] at ih
        rw [hb, bind_tc_ok, WP.spec_ok]
        exact ⟨⟨by change j.val ≤ 14; omega,br,ih⟩,by change j.val < i.val; omega⟩
      · rename_i hbit
        rw [if_pos (not_not.mp hbit)] at ih
        exact (WP.spec_ok _).mpr ⟨⟨by change j.val ≤ 14; omega,ar,ih⟩,
          by change j.val < i.val; omega⟩
    · rename_i h
      change ¬ 0 < i.val at h
      rw [show i.val = 0 by omega, smallMul] at ih
      exact (WP.spec_ok _).mpr ⟨hq,ih⟩
  · exact ⟨by decide,by unfold Reduced; decide +kernel,by rw [inf_val]; rfl⟩

theorem generator_spec (r : Jacobian) (d : Std.U16 × Bool) (p : Aff) (z : Limbs)
    (hr : Reduced (xy r.1)) (hp : Reduced (xy p)) :
    add_generator r d p z ⦃ fun j => Reduced (xy j.1) ∧
      xyz j = addGenerator (xyz r) (digitPair d) (xy p) (limbsVal z) ⦄ := by
  rcases d with ⟨m,neg⟩
  have hm : m = 0#u16 ↔ m.val = 0 := ⟨fun h => h ▸ rfl,fun h => UScalar.eq_of_val_eq h⟩
  simp only [add_generator, uncurry, digitPair, addGenerator, hm]
  split
  · exact (WP.spec_ok _).mpr ⟨hr,rfl⟩
  obtain ⟨⟨q,w⟩,hq,hqr,eq⟩ := WP.spec_imp_exists (small_spec m p hp)
  obtain ⟨u,hu,eu⟩ := WP.spec_imp_exists (inv_spec w)
  obtain ⟨c,hc,ec⟩ := WP.spec_imp_exists (mul_spec u z)
  obtain ⟨a,ha,ea⟩ := WP.spec_imp_exists (scale_spec q c)
  have ar : Reduced (xy a) := ea.symm ▸ hqr.scaleXY _
  obtain ⟨b,hb,eb⟩ := WP.spec_imp_exists (negate_spec a)
  have br : Reduced (xy b) := eb.symm ▸ ar.neg
  rw [← eq]
  simp only [hq,hu,hc,ha,bind_tc_ok,xyz,← eu,← ec,← ea]
  split
  · rw [hb,bind_tc_ok,← eb]
    obtain ⟨j,hj,ej⟩ := WP.spec_imp_exists (mixed_spec r b hr br)
    rw [hj,WP.spec_ok]
    exact ⟨show Reduced (xyz j).1 by rw [ej]; exact add_reduced (b := (xy b,1)) hr br,ej⟩
  · rw [bind_tc_ok]
    obtain ⟨j,hj,ej⟩ := WP.spec_imp_exists (mixed_spec r a hr ar)
    rw [hj,WP.spec_ok]
    exact ⟨show Reduced (xyz j).1 by rw [ej]; exact add_reduced (b := (xy a,1)) hr ar,ej⟩

private theorem strauss_spec (t : Tbl) (z : Limbs) (a b g h : Digs) (ht : Good t) :
    ecmult_loop t z a b g h INFINITY 129#usize ⦃ fun r => Reduced (xy r.1) ∧
      xyz r = strauss (t.val.map xy) (limbsVal z) (a.val.map digitPair) (b.val.map digitPair)
        (g.val.map digitPair) (h.val.map digitPair) gejInfinity 129 ⦄ := by
  let run := strauss (t.val.map xy) (limbsVal z) (a.val.map digitPair) (b.val.map digitPair)
    (g.val.map digitPair) (h.val.map digitPair)
  have eg : xy ecmult.G = G := by decide +kernel
  have eh : xy ecmult.H = H := by decide +kernel
  unfold ecmult_loop
  apply loop.spec_decr_nat (measure := fun (_,i) => i.val)
    (inv := fun (r,i) => i.val ≤ 129 ∧ Reduced (xy r.1) ∧ run (xyz r) i.val = run gejInfinity 129)
  · rintro ⟨r,i⟩ ⟨hi,hr,ih⟩
    dsimp only at hi hr ih ⊢
    unfold ecmult_loop.body
    split
    · rename_i pos
      change 0 < i.val at pos
      have sub : ∃ j, i - 1#usize = ok j ∧ j.val = i.val - 1 :=
        WP.spec_imp_exists (by step as ⟨j,hj⟩; exact hj)
      obtain ⟨j,hj,ej⟩ := sub
      have hj' : j.val < (129#usize).val := by change j.val < 129; omega
      obtain ⟨u,hu,eu⟩ := WP.spec_imp_exists (double_spec r)
      have ur : Reduced (xyz u).1 := by rw [eu]; exact double_reduced _
      obtain ⟨v,hv,vr,ev⟩ := WP.spec_imp_exists (digit_spec u
        (a.val[j.val]'(by rw [a.property]; exact hj')) t false ur ht)
      obtain ⟨w,hw,wr,ew⟩ := WP.spec_imp_exists (digit_spec v
        (b.val[j.val]'(by rw [b.property]; exact hj')) t true vr ht)
      obtain ⟨x,hx,xr,ex⟩ := WP.spec_imp_exists (generator_spec w
        (g.val[j.val]'(by rw [g.property]; exact hj')) ecmult.G z wr (by unfold Reduced; decide +kernel))
      obtain ⟨y,hy,yr,ey⟩ := WP.spec_imp_exists (generator_spec x
        (h.val[j.val]'(by rw [h.property]; exact hj')) ecmult.H z xr (by unfold Reduced; decide +kernel))
      simp only [hj,hu,hv,hw,hx,hy,array_index_eq a j hj',array_index_eq b j hj',
        array_index_eq g j hj',array_index_eq h j hj',bind_tc_ok,WP.spec_ok]
      refine ⟨⟨by omega,yr,?_⟩,by omega⟩
      rw [← ih, show i.val = j.val+1 by omega]
      unfold run
      rw [strauss.eq_2, get_map a _ _ _ hj',get_map b _ _ _ hj',
        get_map g _ _ _ hj',get_map h _ _ _ hj',ey,ex,ew,ev,eu,eg,eh]
    · rename_i hi'
      change ¬ 0 < i.val at hi'
      rw [show i.val = 0 by omega] at ih
      exact (WP.spec_ok _).mpr ⟨hr,ih⟩
  · exact ⟨by decide,by unfold Reduced; decide +kernel,by rw [inf_val]; rfl⟩

private theorem run_spec (t : Tbl) (z v w g : Limbs) (ht : Good t) :
    (do
      let a ← wnaf v false
      let b ← wnaf w false
      let c ← wnaf (pack (digit g 0) (digit g 1) (digit g 2) (digit g 3)) true
      let d ← wnaf (pack (digit g 4) (digit g 5) (digit g 6) (digit g 7)) true
      let r ← ecmult_loop t z a b c d INFINITY 129#usize
      let (p,z') := r
      let u ← fe_multiply z' z
      ok (p,u)) ⦃ fun j =>
        let r := strauss (t.val.map xy) (limbsVal z)
          (Simplicity.Secp.wnaf (limbsVal v) false) (Simplicity.Secp.wnaf (limbsVal w) false)
          (Simplicity.Secp.wnaf (limbsVal g % 2^128) true)
          (Simplicity.Secp.wnaf (limbsVal g / 2^128) true) gejInfinity 129
        Reduced (xy j.1) ∧ xyz j = (r.1, feMul r.2 (limbsVal z)) ⦄ := by
  obtain ⟨a, ha, ea⟩ := WP.spec_imp_exists (wnaf_spec v false)
  obtain ⟨b, hb, eb⟩ := WP.spec_imp_exists (wnaf_spec w false)
  obtain ⟨c, hc, ec⟩ := WP.spec_imp_exists (wnaf_spec
    (pack (digit g 0) (digit g 1) (digit g 2) (digit g 3)) true)
  obtain ⟨d, hd, ed⟩ := WP.spec_imp_exists (wnaf_spec
    (pack (digit g 4) (digit g 5) (digit g 6) (digit g 7)) true)
  obtain ⟨⟨p,z'⟩,hr,rp,er⟩ := WP.spec_imp_exists (strauss_spec t z a b c d ht)
  obtain ⟨u,hu,eu⟩ := WP.spec_imp_exists (mul_spec z' z)
  rw [ea,eb,ec,ed,low_four,high_four g 4] at er
  simp only [ha,hb,hc,hd,hr,hu,bind_tc_ok,uncurry,WP.spec_ok]
  have er' := congrArg (fun a : Gej => (a.1, feMul a.2 (limbsVal z))) er
  simp only [xyz, ← eu] at er'
  exact ⟨rp,er'⟩

set_option maxRecDepth 2048 in
theorem ecmult_spec (k : Limbs) (a : Jacobian) (g : Limbs) (ha : Reduced (xy a.1)) :
    ecmult k a g ⦃ fun j => Reduced (xy j.1) ∧
      xyz j = Simplicity.Secp.ecmult (limbsVal k) (xyz a) (limbsVal g) ⦄ := by
  rcases a with ⟨p,z⟩
  obtain ⟨v,hv,ev⟩ := normalize scalarMod k
  obtain ⟨w,hw,ew⟩ := normalize scalarMod g
  change limbsVal v = scNorm (limbsVal k) at ev
  change limbsVal w = scNorm (limbsVal g) at ew
  have nil : Good (Array.repeat 8#usize (ZERO,ZERO)) := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    unfold Reduced; decide +kernel
  have skip := run_spec _ ONE ZERO ZERO w nil
  simp only [Array.repeat, List.map_replicate, xy, zero_val, one_val] at skip
  simp (disch := decide) only [ecmult, scalar_normalize, hv,hw,bind_tc_ok, equal_refines,
    zero_val, uncurry, index_digit, Simplicity.Secp.ecmult, ← ev, ← ew, gejIsInfinity, xyz]
  split
  · rename_i h
    simp only [h, Bool.true_or, ↓reduceIte, bind_tc_ok, uncurry]
    exact skip
  rename_i h
  simp only [Bool.eq_false_iff.mpr h, Bool.false_or]
  split
  · simp only [bind_tc_ok, uncurry]
    exact skip
  · obtain ⟨⟨t,c⟩,ht,gt,et⟩ := WP.spec_imp_exists (odd_spec (p,z) ha)
    obtain ⟨⟨l,r⟩,hs,es⟩ := WP.spec_imp_exists (split_spec v
      (by rw [ev]; exact Nat.mod_lt _ secpN_prime.pos))
    simp only [xyz] at et
    simp only [ht,hs,bind_tc_ok,uncurry,← et,← es]
    exact run_spec t c l r w gt

theorem linear_refines (k : Limbs) (p : Aff) (g : Limbs) (q : Aff)
    (hp : Reduced (xy p)) (hq : Reduced (xy q)) :
    linear_verify k p g q = ok (linearVerify1 (limbsVal k) (xy p) (limbsVal g) (xy q)) := by
  obtain ⟨a,ha,ar,ea⟩ := WP.spec_imp_exists (ecmult_spec k (p,ONE) g hp)
  have he := equiv_refines a (q,ONE) ar hq
  rw [ea] at he
  simp only [xyz,one_val] at he
  simp only [linear_verify, on_curve_refines, xyz, one_val, bind_tc_ok, ha, he,
    linearVerify1, geIsOnCurve, gejGeEquiv]
  cases gejIsOnCurve (xy p,1) <;> cases gejIsOnCurve (xy q,1) <;> rfl

end SimplicityCore.Verification.Jets.Secp
