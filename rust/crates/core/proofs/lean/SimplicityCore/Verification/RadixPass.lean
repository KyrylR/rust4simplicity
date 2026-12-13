/- Stable radix-sort pass over 32-byte digests for maximal-sharing checks. -/
import SimplicityCore.Verification.Common

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open simplicity_core

namespace SimplicityCore.Verification.Radix

export SimplicityCore.Verification.Common (Digest Digests Order)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-! ### Stable scatter and suffix order -/

section
variable {n : Nat} (d : Fin n → Nat)

def freq (k r : Nat) := ∑ i, if i.val < r ∧ d i = k then 1 else 0
def base (k : Nat) := ∑ i, if d i < k then 1 else 0

theorem freq_next (k : Nat) (i : Fin n) : freq d k (i.val+1) = freq d k i.val + if d i = k then 1 else 0 := by
  have e : (∑ j, if j = i then (if d i = k then 1 else 0) else 0) = if d i = k then 1 else 0 := by simp
  unfold freq
  rw [← e, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = i
  · subst j; simp
  · rw [if_neg hj, add_zero]
    have h : j.val ≠ i.val := fun h => hj (Fin.ext h)
    simp only [show j.val < i.val + 1 ↔ j.val < i.val by omega]

theorem freq_mono (k : Nat) {r s : Nat} (h : r ≤ s) : freq d k r ≤ freq d k s :=
  Finset.sum_le_sum fun _ _ => by split_ifs <;> omega

theorem base_next (k : Nat) : base d (k+1) = base d k + freq d k n := by
  unfold base freq
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> omega

theorem base_le (k : Nat) : base d k ≤ n :=
  (Finset.sum_le_sum fun _ _ => by split_ifs <;> omega : base d k ≤ ∑ _ : Fin n, 1).trans_eq (by simp)

theorem full_perm (σ : Equiv.Perm (Fin n)) (k : Nat) : freq (d ∘ σ) k n = freq d k n := by
  simpa only [freq, Function.comp_def, Fin.isLt, true_and] using Equiv.sum_comp σ (fun i => if d i = k then 1 else 0)

theorem base_perm (σ : Equiv.Perm (Fin n)) (k : Nat) : base (d ∘ σ) k = base d k :=
  Equiv.sum_comp σ (fun i => if d i < k then 1 else 0)

private theorem upper (i : Fin n) : base d (d i) + freq d (d i) i.val < base d (d i + 1) := by
  have h := freq_mono d (d i) (Nat.succ_le_of_lt i.isLt)
  rw [freq_next d _ i, if_pos rfl] at h
  rw [base_next]
  omega

def pos (i : Fin n) : Fin n := ⟨_, (upper d i).trans_le (base_le d _)⟩

theorem stable {i j : Fin n} : pos d i < pos d j ↔ d i < d j ∨ (d i = d j ∧ i < j) := by
  have f : ∀ a b, d a < d b ∨ (d a = d b ∧ a < b) → pos d a < pos d b := fun a b h => by
    change base d (d a) + freq d (d a) a.val < base d (d b) + freq d (d b) b.val
    rcases h with h | ⟨h, h'⟩
    · exact (upper d a).trans_le ((Finset.sum_le_sum fun _ _ => by
          split_ifs <;> omega : base d (d a+1) ≤ base d (d b)).trans (Nat.le_add_right _ _))
    · have h₂ := freq_mono d (d a) (Nat.succ_le_of_lt (Fin.lt_def.mp h'))
      rw [freq_next d _ a, if_pos rfl] at h₂
      rw [← h]; omega
  refine ⟨fun h => ?_, f i j⟩; by_contra hn
  have ne : i ≠ j := fun e => (ne_of_lt h) (congrArg (pos d) e)
  exact (not_lt_of_ge h.le) (f j i (by omega))

noncomputable def scatter : Equiv.Perm (Fin n) :=
  Equiv.ofBijective (pos d) (Finite.injective_iff_bijective.mp fun i j h => by
    have h₁ := (stable d (i := i) (j := j)).not.mp (not_lt.mpr h.ge)
    have h₂ := (stable d (i := j) (j := i)).not.mp (not_lt.mpr h.le); omega)

def atIndex (xs : Digests) (i : Fin xs.length) : Digest := xs.val[i.val]
def digit (xs : Digests) (b : Fin 32) (i : Fin xs.length) : Nat :=
  ((atIndex xs i).val[b.val]'(by rw [Array.length_eq]; exact b.isLt)).val

def Grouped (xs : Digests) (σ : Equiv.Perm (Fin xs.length)) (k : Nat) :=
  ∀ i j l, i ≤ j → j ≤ l → (∀ b : Fin 32, k ≤ b.val → digit xs b (σ i) = digit xs b (σ l)) →
    ∀ b : Fin 32, k ≤ b.val → digit xs b (σ i) = digit xs b (σ j)

theorem group_step {xs : Digests} {σ : Equiv.Perm (Fin xs.length)} (b : Fin 32) (h : Grouped xs σ (b.val+1)) :
    Grouped xs ((scatter (digit xs b ∘ σ)).symm.trans σ) b.val := by
  let f := digit xs b ∘ σ; let p := scatter f
  have step : ∀ i j, i ≤ j → f (p.symm i) ≤ f (p.symm j) ∧ (f (p.symm i) = f (p.symm j) → p.symm i ≤ p.symm j) := fun i j hij => by
    have q : ¬ pos f (p.symm j) < pos f (p.symm i) := by change ¬ p _ < p _; simpa using not_lt.mpr hij
    rw [stable] at q; omega
  intro i j l hij hjl eq c hc; have e : f (p.symm i) = f (p.symm l) := eq b le_rfl
  obtain ⟨a, ab⟩ := step i j hij
  obtain ⟨z, bc⟩ := step j l hjl
  have m := le_antisymm a (z.trans e.ge)
  rcases eq_or_lt_of_le hc with r | r
  · cases Fin.ext r; exact m
  · exact h _ _ _ (ab m) (bc (m.symm.trans e)) (fun t ht => eq t (by omega)) c r
end

/-! ### Histogram, prefix sums and scatter -/

abbrev Ends := Array Std.U32 256#usize
def slot (e : Ends) (k : Nat) (h : k < 256) := (e.val[k]'(by rw [Array.length_eq]; exact h)).val

private theorem write (e : Ends) (k : Std.Usize) (x : Std.U32) (j : Nat) (h : j < 256) :
    slot (e.set k x) j h = if k.val = j then x.val else slot e j h := by
  unfold slot; by_cases m : k.val = j
  · subst j; simp only [Array.set_val_eq, List.getElem_set_self, ↓reduceIte]
  · simp only [Array.set_val_eq, List.getElem_set_ne m, m, ↓reduceIte]

theorem pred_usize {n : Std.Usize} (h : 0 < n.val) : ∃ i, n - 1#usize = ok i ∧ n.val = i.val + 1 := by
  obtain ⟨i, e, v, _⟩ := WP.spec_imp_exists (UScalar.sub_bv_spec (x := n) (y := 1#usize) h)
  change i.val = n.val - 1 at v; exact ⟨_, e, by omega⟩

variable {xs : Digests} {b : Std.Usize} {t : Fin 32} (small : xs.length < 2^32) (bt : b.val = t.val)

include bt in
private theorem read_digit (i : Fin xs.length) :
    ∃ x, Array.index_usize (atIndex xs i) b = ok x ∧
      (UScalar.cast .Usize x).val = digit xs t i ∧ (UScalar.cast .Usize x).val < 256 := by
  rw [array_index_eq _ _ (bt ▸ t.isLt)]
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [U8.cast_Usize_val_eq]
    unfold digit; simp only [bt]
  · rw [U8.cast_Usize_val_eq]; exact UScalar.hBounds _

private theorem hist_slot_step {e : Ends} {d : Fin xs.length → Nat} (small : xs.length < 2^32)
    (a : Fin xs.length) {k : Std.Usize} (hx : k.val < 256) (kd : k.val = d a)
    (p : ∀ j hj, slot e j hj + freq d j (a.val + 1) = freq d j xs.length) (j : Nat) (hj : j < 256) :
    slot (e.set k (u32 (slot e k.val hx + 1))) j hj + freq d j a.val = freq d j xs.length := by
  have q := p j hj
  rw [freq_next d j a] at q
  rw [write]
  by_cases eq : k.val = j
  · subst j
    rw [if_pos rfl]; rw [if_pos kd.symm] at q
    have lim := base_le d (k.val + 1)
    rw [base_next] at lim
    rw [val32 (by omega)]; omega
  · rw [if_neg eq]
    rw [if_neg (kd ▸ eq), add_zero] at q; exact q

include small bt in
private theorem histogram :
    infer.radix_pass_loop0 xs b (Array.repeat 256#usize 0#u32) (Slice.len xs) ⦃ fun e =>
      ∀ k h, slot e k h = freq (digit xs t) k xs.length ⦄ := by
  let d := digit xs t; unfold infer.radix_pass_loop0
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun (e, n) => n.val ≤ xs.length ∧ ∀ k h,
    slot e k h + freq d k n.val = freq d k xs.length)
  · rintro ⟨e, n⟩ ⟨hn, p⟩
    unfold infer.radix_pass_loop0.body; dsimp only
    split
    · rename_i hp
      obtain ⟨i, ei, vi⟩ := pred_usize (n := n) hp
      have hi : i.val < xs.length := by omega
      let a : Fin xs.length := ⟨_, hi⟩
      obtain ⟨x, ex, vx, hx⟩ := read_digit bt a
      let k := UScalar.cast .Usize x
      have idx : Slice.index_usize xs i = ok (atIndex xs a) := slice_index_usize_ok _ _ hi
      simp only [ei, slice_len_ok, bind_tc_ok, UScalar.lt_equiv, Slice.len_val, hi, ↓reduceIte,
        idx, ex, lift, array_index_eq e _ hx, inc32, array_update_eq e _ _ hx, WP.spec_ok]
      refine ⟨⟨hi.le, fun j hj => ?_⟩, by omega⟩
      exact hist_slot_step small a hx vx (vi ▸ p) j hj
    · rename_i hp
      change ¬ 0 < n.val at hp
      simp only [WP.spec_ok]
      exact fun j hj => by simpa [show n.val = 0 by omega, freq, d] using p j hj
  · exact ⟨by rw [Slice.len_val], fun _ _ => by
        simp only [slot, Array.repeat_val, List.getElem_replicate, Slice.len_val]; exact Nat.zero_add _⟩

private theorem accum_slot_step {a : Ends} {d : Fin xs.length → Nat} {m n : Std.U32} {k : Std.Usize} {v : Std.U32}
    (hmn : m.val = n.val - 1) (hn : n.val ≤ 256) (hp : 0 < n.val) (vk : k.val = 256 - n.val)
    (hv : v.val = base d (256 - m.val))
    (q : ∀ j hj, slot a j hj = if j < 256 - n.val then base d (j + 1) else freq d j xs.length)
    (j : Nat) (hj : j < 256) :
    slot (a.set k v) j hj = if j < 256 - m.val then base d (j + 1) else freq d j xs.length := by
  rw [write, q]
  by_cases eq : k.val = j
  · rw [if_pos eq, if_pos (by omega), show j + 1 = 256 - m.val by omega]; exact hv
  · rw [if_neg eq]; split_ifs <;> first | rfl | omega

include small in
private theorem accum {e : Ends} (d : Fin xs.length → Nat) (p : ∀ k h, slot e k h = freq d k xs.length) :
    infer.radix_pass_loop1 e 256#u32 0#u32 ⦃ fun a => ∀ k h, slot a k h = base d (k+1) ⦄ := by
  unfold infer.radix_pass_loop1
  apply loop.spec_decr_nat (measure := fun (_, n, _) => n.val)
    (inv := fun (a, n, s) => n.val ≤ 256 ∧ s.val = base d (256-n.val) ∧ ∀ k h,
      slot a k h = if k < 256-n.val then base d (k+1) else freq d k xs.length)
  · rintro ⟨a, n, s⟩ ⟨hn, hs, q⟩
    unfold infer.radix_pass_loop1.body; dsimp only
    split
    · rename_i hp
      change 0 < n.val at hp
      obtain ⟨m, em, vm⟩ := u32_sub_ok (x := n) (y := 1#u32) hp
      change m.val = n.val - 1 at vm
      let r := u32 ((255#u32).val - m.val)
      have vr : r.val = 256 - n.val := by
        change (u32 (255 - m.val)).val = _
        rw [val32 (by omega)]; omega
      have mask : r &&& 255#u32 = r := UScalar.eq_of_val_eq (by
        rw [UScalar.val_and]
        exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 8) (by change r.val < 256; omega))
      let k := UScalar.cast .Usize r
      have vk : k.val = 256 - n.val := (U32.cast_Usize_val_eq _).trans vr
      have hk : k.val < 256 := by omega
      unfold r at mask; unfold k r at hk
      simp only [em, bind_tc_ok, sub32 (x := 255#u32) (y := m) (by change m.val ≤ 255; omega),
        lift, mask, array_index_eq a _ hk, add32, array_update_eq a _ _ hk, WP.spec_ok]
      have h : s.val + slot a k.val hk = base d (256 - m.val) := by
        rw [q, if_neg (by omega), hs, show 256 - m.val = 256 - n.val + 1 by omega, base_next, vk]
      have hv : (u32 (s.val + slot a k.val hk)).val = base d (256 - m.val) := by
        rw [h, val32 ((base_le d _).trans_lt small)]
      refine ⟨⟨by omega, hv, fun j hj => ?_⟩, by omega⟩
      exact accum_slot_step vm hn hp vk hv q j hj
    · rename_i hp
      change ¬ 0 < n.val at hp
      exact (WP.spec_ok _).mpr fun j hj => by rw [q, if_pos (by omega)]
  · exact ⟨by decide, by change 0 = base d 0; simp [base], fun k _ => by
        change _ = if k < 0 then _ else _; simp only [Nat.not_lt_zero, ↓reduceIte, p]⟩

def Entry (a : Order) (i j : Nat) : Prop := ∃ v : Std.U32, a.val[i]? = some v ∧ v.val = j

theorem Entry.read {a : Order} {i : Std.Usize} {j : Nat} (p : Entry a i.val j) :
    i.val < a.length ∧ ∃ v, Slice.index_usize a i = ok v ∧ v.val = j :=
  let ⟨v, h, r⟩ := p; ⟨(List.getElem?_eq_some_iff.mp h).choose, v, by simp [Slice.index_usize, h], r⟩

theorem put {a : Order} {p v : Std.Usize} {j : Nat} (hp : p.val < a.length) (hv : v.val = j) (hj : j < 2^32) :
    Entry (a.set p (UScalar.cast .U32 v)) p.val j :=
  ⟨_, by rw [Slice.set_val_eq, List.getElem?_set_self hp], by rw [UScalar.cast_val_eq, hv]; exact Nat.mod_eq_of_lt hj⟩

theorem keep {a : Order} {i j : Nat} {k : Std.Usize} {v : Std.U32} (h : k.val ≠ i) (e : Entry a i j) :
    Entry (a.set k v) i j := by
  unfold Entry
  rw [Slice.set_val_eq, List.getElem?_set_ne h]; exact e

def Ordered (xs : Digests) (a : Order) (r : Nat) := ∃ σ : Equiv.Perm (Fin xs.length), Grouped xs σ r ∧ ∀ i, Entry a i.val (σ i).val

private theorem dist_slot_step {c : Ends} {d : Fin xs.length → Nat} (j : Fin xs.length)
    {k : Std.Usize} {z : Std.U32} (vk : k.val = d j) (vz : z.val = (scatter d j).val)
    (q : ∀ l hl, slot c l hl = base d l + freq d l (j.val + 1)) (l : Nat) (hl : l < 256) :
    slot (c.set k z) l hl = base d l + freq d l j.val := by
  rw [write]
  by_cases eq : k.val = l
  · subst l
    rw [if_pos rfl, vz, vk]; rfl
  · rw [if_neg eq, q, freq_next d l j, if_neg (vk ▸ eq), add_zero]

include bt small in
private theorem distribute {a : Order} {e : Ends} (out : Order) (σ : Equiv.Perm (Fin xs.length))
    (hg : Grouped xs σ (t.val+1)) (input : ∀ i, Entry a i.val (σ i).val) (hist : ∀ k h, slot e k h = base (digit xs t) (k+1)) :
    infer.radix_pass_loop2 xs a out b e (Slice.len xs)
      ⦃ fun (s, o) => s = .Err .Workspace ∧ out.length < xs.length ∨ s = .Ok () ∧ Ordered xs o t.val ⦄ := by
  let d := digit xs t ∘ σ; let π := scatter d
  unfold infer.radix_pass_loop2
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val)
    (inv := fun (o, c, n) => o.length = out.length ∧ n.val ≤ xs.length ∧ (∀ k h, slot c k h = base d k + freq d k n.val) ∧
      ∀ i, n.val ≤ i.val → Entry o (π i).val (σ i).val)
  · rintro ⟨o, c, n⟩ ⟨len, hn, q, done⟩
    unfold infer.radix_pass_loop2.body; dsimp only
    split
    · rename_i hp
      obtain ⟨i, ei, vi⟩ := pred_usize (n := n) hp
      have hi : i.val < xs.length := by omega
      let j : Fin xs.length := ⟨_, hi⟩; obtain ⟨ha, v, ev, vv⟩ := Entry.read (i := i) (input j)
      let u := UScalar.cast .Usize v; have vu : u.val = (σ j).val := (U32.cast_Usize_val_eq v).trans vv
      have read : Slice.index_usize xs u = ok (atIndex xs (σ j)) := slice_index_eq _ vu (σ j).isLt
      obtain ⟨x, ex, vx, hx⟩ := read_digit bt (σ j)
      let k := UScalar.cast .Usize x; have vk : k.val = d j := vx
      have st : slot c k.val hx = (π j).val + 1 := by
        rw [q, vi, show i.val = j.val from rfl, freq_next d _ j, if_pos vk.symm, ← add_assoc]
        change _ = base d (d j) + freq d (d j) j.val + 1; rw [vk]
      let w := c.val[k.val]'(by rw [Array.length_eq]; exact hx)
      have ep : core.num.U32.wrapping_sub w 1#u32 = ok (u32 (π j).val) := by
        change w.val = (π j).val + 1 at st
        have h1 : (1#u32).val ≤ w.val := by change 1 ≤ w.val; omega
        rw [sub32 h1, st]; rfl
      let z := u32 (π j).val; let p := UScalar.cast .Usize z
      have vz : z.val = (π j).val := val32 ((π j).isLt.trans small); have vp : p.val = (π j).val := (U32.cast_Usize_val_eq _).trans vz
      have hxs : u.val < xs.length := by rw [vu]; exact (σ j).isLt
      unfold w k at ep; unfold u at hxs read
      simp only [ei, slice_len_ok, bind_tc_ok, ge_iff_le, UScalar.le_equiv, Slice.len_val,
        not_le.mpr ha, ev, lift, not_le.mpr hxs, read, ex, array_index_eq c _ hx, ep, Array.index_mut_usize, ↓reduceIte]
      split
      · rename_i room; change o.length ≤ p.val at room
        exact (WP.spec_ok _).mpr (.inl ⟨rfl, by rw [← len]; exact room.trans_lt (vp.trans_lt (π j).isLt)⟩)
      · rename_i room; have ho : p.val < o.length := Nat.lt_of_not_ge room
        rw [slice_update_ok o _ _ ho]; simp only [bind_tc_ok]
        refine ⟨⟨(Slice.set_length ..).trans len, hi.le, fun l hl => ?_, fun l hl => ?_⟩, vi ▸ Nat.lt_succ_self _⟩
        · exact dist_slot_step j vk vz (vi ▸ q) l hl
        · change i.val ≤ l.val at hl; rcases eq_or_lt_of_le hl with eq | lt
          · obtain rfl : j = l := Fin.ext eq
            rw [← vp]; exact put ho vu ((σ j).isLt.trans small)
          · exact keep (fun m => (ne_of_lt lt) (congrArg Fin.val (π.injective (Fin.ext (vp.symm.trans m))))) (done l (by omega))
    · rename_i hz
      change ¬ 0 < n.val at hz; apply (WP.spec_ok _).mpr
      refine .inr ⟨rfl, π.symm.trans σ, group_step t hg, fun i => ?_⟩
      simpa only [Equiv.apply_symm_apply, Equiv.trans_apply] using done (π.symm i) (by omega)
  · dsimp only; rw [Slice.len_val]
    refine ⟨rfl, le_rfl, fun k h => ?_, fun i hi => (not_le.mpr i.isLt hi).elim⟩
    rw [hist, base_next]
    unfold d; rw [base_perm, full_perm]

include small in
theorem radix_pass {a : Order} (out : Order) {byte : Std.U32} (hb : byte.val < 32) (h : Ordered xs a (byte.val+1)) :
    infer.radix_pass xs a out byte ⦃ fun (s, o) =>
      s = .Err .Workspace ∧ out.length < xs.length ∨ s = .Ok () ∧ Ordered xs o byte.val ⦄ := by
  let t : Fin 32 := ⟨_, hb⟩; have ht : (UScalar.cast .Usize byte).val = t.val := U32.cast_Usize_val_eq _
  obtain ⟨σ, g, q⟩ := h; obtain ⟨u, eu, hu⟩ := WP.spec_imp_exists (histogram small ht)
  obtain ⟨v, ev, hv⟩ := WP.spec_imp_exists (accum small _ hu)
  simp only [infer.radix_pass, lift, and31 hb, bind_tc_ok, slice_len_ok, eu, ev]; exact distribute small ht out σ g q hv

end SimplicityCore.Verification.Radix
