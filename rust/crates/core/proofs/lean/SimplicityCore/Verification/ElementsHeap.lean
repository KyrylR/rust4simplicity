import SimplicityCore.Verification.ElementsInput

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common SimplicityCore.Verification.Sha256
open SimplicityCore.Verification.Merkle SimplicityCore.Verification.Tx
open Simplicity (Hash256 ctx8Init ctx8Finalize)
open Simplicity.Tx Simplicity.Elements
open simplicity_core jets.elements jets.ctx8

namespace SimplicityCore.Verification.Elements

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem size_bound : Usize.max + 1 = 2^UScalarTy.Usize.numBits := by
  simp only [Usize.max,Usize.numBits,UScalarTy.numBits]
  have : 0 < 2 ^ System.Platform.numBits := by positivity
  omega

theorem size64 : Usize.max < 2^64 := by
  have h := size_bound
  simp only [UScalarTy.numBits] at h
  rcases System.Platform.numBits_eq with e|e <;> rw [e] at h <;> omega

theorem size_add (i j : Std.Usize) (h : i.val+j.val ≤ Usize.max) :
    ∃ z, core.num.Usize.wrapping_add i j = ok z ∧ z.val = i.val+j.val := by
  refine ⟨⟨i.bv+j.bv⟩,rfl,?_⟩
  simp only [UScalar.val,BitVec.toNat_add,← size_bound]
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

theorem size_sub (i j : Std.Usize) (h : j.val ≤ i.val) :
    ∃ z, core.num.Usize.wrapping_sub i j = ok z ∧ z.val = i.val-j.val := by
  refine ⟨⟨i.bv-j.bv⟩,rfl,?_⟩
  exact BitVec.toNat_sub_of_le h

theorem half (i : Std.Usize) :
    ∃ z, (i / 2#usize) = ok z ∧ z.val = i.val / 2 :=
  WP.spec_imp_exists (by step as ⟨z,h⟩; exact h)

theorem size_dec (i : Std.Usize) (h : 0 < i.val) :
    ∃ z, (i - 1#usize) = ok z ∧ z.val = i.val - 1 :=
  WP.spec_imp_exists (by step as ⟨z,h⟩; exact h)

abbrev Fees := Slice jets.elements.Fee

def fee (x : jets.elements.Fee) : Simplicity.Elements.Fee := (bytesToHash256 x.asset,x.amount.bv)
def key (x : Hash256) := x.toBytes.map BitVec.toNat
def keys (f : Fees) (i : Nat) := key (fee (f.val.getD i EMPTY_FEE)).1

theorem keys_at (f : Fees) {i : Nat} (h : i < f.length) :
    keys f i = key (fee f.val[i]).1 := by rw [keys,List.getD_eq_getElem _ _ h]

theorem key_inj : Function.Injective key := by
  intro a b h
  exact hash256_toBytes_injective (List.map_injective_iff.mpr (fun _ _ => BitVec.eq_of_toNat_eq) h)

private theorem lex (xs ys : Simplicity.Ctx8.Bytes) :
    lexLess xs ys = true ↔ xs.map BitVec.toNat < ys.map BitVec.toNat := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [lexLess]
  | cons a xs ih =>
    cases ys with
    | nil => simp [lexLess]
    | cons b ys =>
      rw [lexLess,List.map_cons,List.map_cons,List.cons_lt_cons_iff]
      split
      · subst b; simp [ih]
      · rename_i h
        rw [decide_eq_true_eq,or_iff_left (fun ha => h (BitVec.eq_of_toNat_eq ha.1))]
        rfl

theorem key_lt (a b : Hash256) : lexLess a.toBytes b.toBytes = true ↔ key a < key b := lex _ _

theorem cmp (a b : Hash) : jets.tx.compare a b ⦃ fun z =>
    (z < 0#i8 ↔ key (bytesToHash256 a) < key (bytesToHash256 b)) ∧
    (z = 0#i8 ↔ bytesToHash256 a = bytesToHash256 b) ⦄ := by
  simp only [← key_lt,hash_injective.eq_iff]
  exact compare_refines a b

private theorem perm_set {α} (xs : List α) (i : Nat) (h : i < xs.length) (x : α) :
    (x :: xs).Perm (xs[i] :: xs.set i x) := by
  have e := List.set_eq_take_cons_drop xs[i] h
  rw [List.set_getElem_self] at e
  rw [List.set_eq_take_cons_drop x h]
  exact (List.Perm.cons x (Eq.mp (congrArg (List.Perm xs) e) (.refl xs) : xs.Perm (xs.take i ++ xs[i] :: xs.drop (i+1)))).trans
    ((List.Perm.cons x List.perm_middle).trans
      ((List.Perm.swap _ _ _).trans (List.Perm.cons _ List.perm_middle.symm)))

private theorem swap_perm {α} (xs : List α) {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (hne : i ≠ j) : ((xs.set i xs[j]).set j xs[i]).Perm xs := by
  have e := perm_set (xs.set i xs[j]) j (by simpa using hj) xs[i]
  rw [List.getElem_set,if_neg hne] at e
  exact (List.perm_cons xs[j]).mp (e.symm.trans (perm_set xs i hi xs[j]).symm)

/-- A sift may only permute the active prefix. It preserves the sorted suffix. -/
private structure Rearranges (x y : Fees) (n : Nat) : Prop where
  len : y.length = x.length
  perm : ∀ k, n ≤ k → (y.val.take k).Perm (x.val.take k)
  fixed : ∀ k, n ≤ k → keys y k = keys x k
  source : ∀ k, k < n → ∃ i < n, keys y k = keys x i

private theorem same (x : Fees) (n : Nat) : Rearranges x x n :=
  ⟨rfl,fun _ _ => .refl _,fun _ _ => rfl,fun k h => ⟨k,h,rfl⟩⟩

private theorem Rearranges.trans {x y z n} (h : Rearranges x y n) (g : Rearranges y z n) :
    Rearranges x z n := by
  refine ⟨g.len.trans h.len,fun k hk => (g.perm k hk).trans (h.perm k hk),
    fun k hk => (g.fixed k hk).trans (h.fixed k hk),?_⟩
  intro k hk
  obtain ⟨i,hi,e⟩ := g.source _ hk
  obtain ⟨j,hj,t⟩ := h.source _ hi
  exact ⟨j,hj,e.trans t⟩

private theorem swap (f : Fees) (a b : Std.Usize) {n : Nat}
    (ha : a.val < b.val) (hb : b.val < n) (hn : n ≤ f.length) :
    swap_fees f a b ⦃ fun g => Rearranges f g n ∧
      ∀ i, keys g i = if b.val = i then keys f a.val else if a.val = i then keys f b.val else keys f i ⦄ := by
  have x := ha.trans (hb.trans_le hn)
  have y := hb.trans_le hn
  simp only [swap_fees,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val,x,y,↓reduceIte,
    slice_index_usize_ok f a x,slice_index_usize_ok f b y,slice_update_ok _ _ _ x,
    slice_update_ok (f.set a f.val[b.val]) b _ (by rw [Slice.set_length]; exact y),WP.spec_ok]
  let g := (f.set a f.val[b.val]).set b f.val[a.val]
  have eq (i : Nat) : keys g i = if b.val = i then keys f a.val else
      if a.val = i then keys f b.val else keys f i := by
    simp only [keys,g,Slice.set,Slice.setAtNat,List.getD_eq_getElem?_getD,List.getElem?_set,
      List.length_set,List.getElem?_eq_getElem x,List.getElem?_eq_getElem y,x,y,↓reduceIte]
    split_ifs <;> rfl
  refine ⟨⟨by simp only [Slice.set_length],?_,?_,?_⟩,eq⟩
  · intro k hk
    change (((f.val.set a.val _).set b.val _).take k).Perm _
    have pa : a.val < (f.val.take k).length := by rw [List.length_take]; exact lt_min (by omega) x
    have pb : b.val < (f.val.take k).length := by rw [List.length_take]; exact lt_min (by omega) y
    simpa only [List.take_set,List.getElem_take] using swap_perm _ pa pb ha.ne
  · intro i hi; rw [eq,if_neg (by omega),if_neg (by omega)]
  · intro i hi; rw [eq]; split_ifs
    · exact ⟨_,ha.trans hb,rfl⟩
    · exact ⟨_,hb,rfl⟩
    · exact ⟨_,hi,rfl⟩

private def Child (p i : Nat) := 2*p+1 ≤ i ∧ i ≤ 2*p+2

private def Heap (f : Fees) (lo n : Nat) :=
  ∀ p i, lo ≤ p → Child p i → i < n → keys f i ≤ keys f p

/-- Only the current root can violate heap order. Its parent still dominates
both children, so promoting the larger one repairs the edge above it. -/
private structure Hole (f : Fees) (lo n r : Nat) : Prop where
  lower : lo ≤ r
  edges : ∀ p i, lo ≤ p → Child p i → i < n → p ≠ r → keys f i ≤ keys f p
  above : ∀ p i, lo ≤ p → Child p r → Child r i → i < n → keys f i ≤ keys f p

private theorem promote {f g : Fees} {lo n r c : Nat} (h : Hole f lo n r)
    (hc : Child r c) (lt : c < n)
    (best : ∀ i, Child r i → i < n → keys f i ≤ keys f c) (up : keys f r < keys f c)
    (eq : ∀ i, keys g i = if c = i then keys f r else if r = i then keys f c else keys f i) :
    Hole g lo n c := by
  have l := h.lower
  have rc : r < c := by unfold Child at hc; omega
  constructor
  · omega
  · intro p i lp pi hi ne
    rw [eq,eq,if_neg (Ne.symm ne)]
    by_cases pr : r = p
    · subst p; rw [if_pos rfl]
      split
      · exact up.le
      · rw [if_neg (by unfold Child at pi; omega)]
        exact best _ pi hi
    rw [if_neg pr]
    split
    · rename_i e; subst i; unfold Child at pi hc; omega
    split
    · rename_i e; subst i; exact h.above _ _ lp pi hc lt
    exact h.edges _ _ lp pi hi (Ne.symm pr)
  · intro p i lp pc ci hi
    have pr : p = r := by unfold Child at pc hc; omega
    subst p
    have ic : c < i := by unfold Child at ci; omega
    rw [eq,if_neg (by omega),if_neg (by omega),eq,if_neg (by omega),if_pos rfl]
    exact h.edges _ _ (by omega) ci hi (by omega)

private theorem larger (f : Fees) (l n : Std.Usize) {r : Nat}
    (hl : l.val = 2*r+1) (lt : l.val < n.val) (hn : n.val ≤ f.length) :
    larger_child f l n ⦃ fun c => Child r c.val ∧ c.val < n.val ∧
      ∀ i, Child r i → i < n.val → keys f i ≤ keys f c.val ⦄ := by
  have x := lt.trans_le hn
  obtain ⟨j,ej,hj⟩ := size_add l 1#usize (x.trans_le f.length_ineq)
  change j.val = l.val+1 at hj
  simp only [larger_child,ej,slice_len_ok,bind_tc_ok,UScalar.lt_equiv,Slice.len_val,x,↓reduceIte]
  split
  · rename_i hjn
    have y := hjn.trans_le hn
    simp only [y,↓reduceIte,slice_index_usize_ok f l x,slice_index_usize_ok f j y,bind_tc_ok]
    apply WP.spec_bind (cmp _ _); rintro z ⟨hz,_⟩
    change z < 0#i8 ↔ key (fee f.val[l.val]).1 < key (fee f.val[j.val]).1 at hz
    rw [← keys_at f x,← keys_at f y] at hz
    split <;> rename_i h <;> rw [WP.spec_ok] <;>
      refine ⟨by unfold Child; omega,by omega,fun i hi _ => ?_⟩ <;>
      have e : i = l.val ∨ i = j.val := by unfold Child at hi; omega
    · rcases e with rfl|rfl
      · exact (hz.mp h).le
      · exact le_rfl
    · rcases e with rfl|rfl
      · exact le_rfl
      · exact le_of_not_gt (mt hz.mpr h)
  · rw [WP.spec_ok]
    refine ⟨by unfold Child; omega,lt,fun i hi _ => ?_⟩
    rw [show i = l.val by unfold Child at hi; omega]

private theorem sift_ok (f : Fees) (a n : Std.Usize) (hn : n.val ≤ f.length)
    (heap : Heap f (a.val+1) n.val) :
    sift f a n ⦃ fun g => Rearranges f g n.val ∧ Heap g a.val n.val ⦄ := by
  unfold sift sift_loop
  apply loop.spec_decr_nat (measure := fun (_,_,k) => k.val)
    (inv := fun (g,r,k) => Rearranges f g n.val ∧ Hole g a.val n.val r.val ∧
      2^64 ≤ (r.val+1)*2^k.val)
  · rintro ⟨g,r,k⟩ ⟨perm,h,bound⟩
    dsimp only
    have ng := hn.trans_eq perm.len.symm
    have nm := ng.trans g.length_ineq
    have stop (le : n.val / 2 ≤ r.val) : Heap g a.val n.val := by
      intro p i l e t
      exact h.edges _ _ l e t (by unfold Child at e; omega)
    unfold sift_loop.body
    split
    case isFalse =>
      rename_i z
      have hz : k.val = 0 := Nat.eq_zero_of_not_pos z
      rw [hz,pow_zero,mul_one] at bound
      have := size64
      exact (WP.spec_ok _).mpr ⟨perm,stop (by omega)⟩
    rename_i pos
    obtain ⟨k',ek,vk⟩ := u32_sub_ok (x := k) (y := 1#u32) pos
    change k'.val = k.val - 1 at vk
    change 0 < k.val at pos
    obtain ⟨m,em,vm⟩ := half n
    rw [ek,bind_tc_ok,em,bind_tc_ok]
    split
    · rename_i le; exact (WP.spec_ok _).mpr ⟨perm,stop (vm ▸ (show m.val ≤ r.val from le))⟩
    rename_i lt
    have small : r.val < n.val / 2 := (Nat.lt_of_not_le lt).trans_eq vm
    have hr : r.val < g.length := by omega
    let dbl : Std.Usize := ⟨r.bv * (2#usize).bv⟩
    have ed : core.num.Usize.wrapping_mul r 2#usize = ok dbl := rfl
    have vd : dbl.val = 2*r.val := by
      change (r.bv * (2#usize).bv).toNat = _
      rw [BitVec.toNat_mul,UScalar.bv_toNat,UScalar.bv_toNat,← (show Usize.max + 1 = 2^System.Platform.numBits from size_bound),
        show (2#usize).val = 2 from rfl,Nat.mod_eq_of_lt (by omega)]; omega
    obtain ⟨l,el,vl⟩ := size_add dbl 1#usize (by change dbl.val + 1 ≤ _; omega)
    change l.val = dbl.val+1 at vl
    simp only [slice_len_ok,bind_tc_ok,ge_iff_le,UScalar.le_equiv,Slice.len_val,not_le.mpr hr,
      ↓reduceIte,ed,el]
    apply WP.spec_bind (larger g l n (r := r.val) (by omega) (by omega) ng)
    rintro c ⟨hc,cn,best⟩
    have cg := cn.trans_le ng
    have rc : r.val < c.val := by unfold Child at hc; omega
    simp only [not_le.mpr cg,↓reduceIte,slice_index_usize_ok g r hr,slice_index_usize_ok g c cg,bind_tc_ok]
    apply WP.spec_bind (cmp _ _); rintro z ⟨hz,_⟩
    change z < 0#i8 ↔ key (fee g.val[r.val]).1 < key (fee g.val[c.val]).1 at hz
    rw [← keys_at g hr,← keys_at g cg] at hz
    split
    · rename_i le
      refine (WP.spec_ok _).mpr ⟨perm,fun p i lp pi hi => ?_⟩
      by_cases eq : p = r.val
      · subst p; exact (best _ pi hi).trans (le_of_not_gt (mt hz.mpr (not_lt.mpr le)))
      exact h.edges _ _ lp pi hi eq
    rename_i lt'
    apply WP.spec_bind (swap g r c rc cn ng); rintro g' ⟨ps,eq⟩
    refine (WP.spec_ok _).mpr ⟨⟨perm.trans ps,promote h hc cn best (hz.mp (lt_of_not_ge lt')) eq,?_⟩,by change k'.val < k.val; omega⟩
    rw [show k.val = k'.val+1 by omega,pow_succ 2 k'.val,← Nat.mul_assoc,Nat.mul_right_comm] at bound
    change 2^64 ≤ (c.val+1)*2^k'.val
    exact bound.trans (Nat.mul_le_mul_right _ (by unfold Child at hc; omega))
  · refine ⟨same _ _,⟨le_rfl,fun p i hp hi lt ne => heap _ _ (by omega) hi lt,?_⟩,?_⟩
    · intro p i hp e; unfold Child at e; omega
    · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem maximum {f n} (h : Heap f 0 n) (i : Nat) (hi : i < n) :
    keys f i ≤ keys f 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases e : i = 0
    · rw [e]
    have lt : (i-1)/2 < i := by omega
    exact (h _ _ (Nat.zero_le ((i-1)/2)) (by unfold Child; omega) hi).trans
      (ih _ lt (lt.trans hi))

private theorem heapify (f : Fees) (n p : Std.Usize) (hn : n.val ≤ f.length) (hp : p.val = n.val/2) :
    sort_fees_loop0 f n p ⦃ fun g => Rearranges f g n.val ∧ Heap g 0 n.val ⦄ := by
  unfold sort_fees_loop0
  apply loop.spec_decr_nat (measure := fun (_,i) => i.val)
    (inv := fun (g,i) => Rearranges f g n.val ∧ Heap g i.val n.val)
  · rintro ⟨g,i⟩ ⟨perm,h⟩
    simp only [sort_fees_loop0.body,gt_iff_lt,UScalar.lt_equiv,show (0#usize).val = 0 from rfl]
    split
    · rename_i pos
      obtain ⟨j,ej,hj⟩ := size_dec i pos
      rw [ej,bind_tc_ok]
      apply WP.spec_bind (sift_ok g j n (hn.trans_eq perm.len.symm) (by rw [show j.val+1=i.val by omega]; exact h))
      rintro _ ⟨ps,hh⟩
      exact (WP.spec_ok _).mpr ⟨⟨perm.trans ps,hh⟩,show j.val < i.val by omega⟩
    · rw [show i.val = 0 by omega] at h
      exact (WP.spec_ok _).mpr ⟨perm,h⟩
  · refine ⟨same _ _,fun i j hp' e hj => ?_⟩
    unfold Child at e; omega

private def Suffix (f : Fees) (n k : Nat) :=
  ∀ i j, n ≤ j → j < k → i < j → keys f i ≤ keys f j

theorem sort_fees_refines (f : Fees) (n : Std.Usize) (hn : n.val ≤ f.length) :
    sort_fees f n ⦃ fun g => g.length = f.length ∧ (g.val.take n.val).Perm (f.val.take n.val) ∧
      ∀ i j, i < j → j < n.val → keys g i ≤ keys g j ⦄ := by
  obtain ⟨p,ep,hp⟩ := half n
  rw [sort_fees,ep,bind_tc_ok]
  apply WP.spec_bind (heapify f n p hn hp); rintro h ⟨ph,hh⟩
  unfold sort_fees_loop1
  apply loop.spec_decr_nat (measure := fun (_,m) => m.val)
    (inv := fun (g,m) => g.length = f.length ∧ m.val ≤ n.val ∧
      (g.val.take n.val).Perm (f.val.take n.val) ∧ Heap g 0 m.val ∧ Suffix g m.val n.val)
  · rintro ⟨g,m⟩ ⟨len,mn,perm,heap,tail⟩
    simp only [sort_fees_loop1.body,gt_iff_lt,UScalar.lt_equiv,show (1#usize).val = 1 from rfl]
    split
    case isFalse =>
      exact (WP.spec_ok _).mpr ⟨len,perm,fun i j ij jn => tail i j (by omega) jn ij⟩
    rename_i pos
    obtain ⟨k,ek,vk⟩ := size_dec m (by omega)
    have km : k.val < m.val := by omega
    rw [ek,bind_tc_ok]
    apply WP.spec_bind (swap g 0#usize k (by change 0 < k.val; omega) km (by omega))
    rintro b ⟨pb,eq⟩
    simp only [show (0#usize).val = 0 from rfl] at eq
    have hb : Heap b 1 k.val := by
      intro i j li e jk
      have : i < j := by unfold Child at e; omega
      rw [eq,eq,if_neg (by omega),if_neg (by omega),if_neg (by omega),if_neg (by omega)]
      exact heap i j (by omega) e (by omega)
    apply WP.spec_bind (sift_ok b 0#usize k (km.le.trans (mn.trans (hn.trans_eq (pb.len.trans len).symm))) hb)
    rintro z ⟨pz,hz⟩
    refine (WP.spec_ok _).mpr ⟨⟨pz.len.trans (pb.len.trans len),km.le.trans mn,
      (pz.perm _ (km.le.trans mn)).trans ((pb.perm _ mn).trans perm),hz,?_⟩,km⟩
    change Suffix z k.val n.val
    intro i j kj jn ij
    rw [pz.fixed _ kj]
    have step (u : Nat) (uj : u < j) : keys b u ≤ keys b j := by
      by_cases e : k.val = j
      · rw [eq j,if_pos e]
        obtain ⟨v,vm,ev⟩ := pb.source u (by omega)
        rw [ev]; exact maximum heap v vm
      have mj : m.val ≤ j := by omega
      rw [pb.fixed _ mj]
      by_cases um : u < m.val
      · obtain ⟨v,vm,ev⟩ := pb.source u um
        rw [ev]; exact tail _ _ mj jn (by omega)
      rw [pb.fixed _ (Nat.le_of_not_lt um)]
      exact tail _ _ mj jn uj
    by_cases ik : i < k.val
    · obtain ⟨v,vl,ev⟩ := pz.source _ ik
      rw [ev]; exact step _ (by omega)
    rw [pz.fixed _ (Nat.le_of_not_lt ik)]
    exact step _ ij
  · exact ⟨ph.len,le_rfl,ph.perm _ le_rfl,hh,fun _ _ h1 h2 => by omega⟩

end SimplicityCore.Verification.Elements
