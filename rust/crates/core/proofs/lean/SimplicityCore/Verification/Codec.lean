/- Unconditional panic freedom for the wire codec, including malformed
   inputs, invalid cursors and insufficient scratch space. -/
import SimplicityCore.Verification.Common
import SimplicityCore.Verification.Merkle

open CoreModels Aeneas
open Aeneas.Std hiding namespace core alloc
open RustM ControlFlow
open SimplicityCore.Verification.Common
open simplicity_core

namespace SimplicityCore.Verification.Codec

set_option maxHeartbeats 2700000
set_option maxRecDepth 4096

theorem wp_of_ok {α : Type} {m : RustM α} {x : α} (h : m = ok x) : m ⦃ fun _ => True ⦄ :=
  WP.exists_imp_spec ⟨x, h, trivial⟩

theorem wp_of_exists {α : Type} {m : RustM α} (h : ∃ x, m = ok x) : m ⦃ fun _ => True ⦄ :=
  let ⟨_, hx⟩ := h; wp_of_ok hx

-- Forget intermediate values at a bind. In particular, a checked Rust
-- error is an ordinary continuation value, never a failure of RustM.
theorem bind_total {α β : Type} {m : RustM α} {k : α → RustM β} {Q : WP.Post β}
    (h : m ⦃ fun _ => True ⦄) (next : ∀ x, k x ⦃ Q ⦄) :
    (m >>= k) ⦃ Q ⦄ := by
  obtain ⟨x, hx, _⟩ := WP.spec_imp_exists h
  rw [hx, bind_tc_ok]; exact next x

theorem masked_lt (x : Std.U32) (m : Std.U32) : (x &&& m).val ≤ m.val := by
  change (x.bv &&& m.bv).toNat ≤ m.bv.toNat
  rw [BitVec.toNat_and]; exact Nat.and_le_right

theorem u32_wrap_mul (x y : Std.U32) :
    core.num.U32.wrapping_mul x y = ok ⟨x.bv * y.bv⟩ := rfl

theorem branch {α : Type} {Q : WP.Post α} {c : Prop} [Decidable c] {l r : RustM α}
    (yes : c → l ⦃ Q ⦄) (no : ¬ c → r ⦃ Q ⦄) :
    (if c then l else r) ⦃ Q ⦄ := by split <;> simp_all

macro "wire_steps" : tactic => `(tactic|
  (repeat' first
    | trivial
    | simp only [lift, bind_tc_ok, slice_len_ok, Std.uncurry, WP.spec_ok, true_and, core.slice.Slice.is_empty,
        u32_wrap_add, u32_wrap_sub, u32_wrap_mul, u64_wrap_add, u64_wrap_sub, u64_wrap_mul]
    | step
    | (with_reducible apply branch <;> intro)
    | split
    | casesm core.result.Result _ _
    | casesm codec.Mode
    | (with_reducible apply bind_total <;> [skip; intro])
    | casesm Prod _ _
    | solve | apply Nat.lt_of_le_of_lt (masked_lt _ _); decide
    | solve | scalar_tac
    | omega))

/-- Declare a `@[step]` totality lemma proved by unfolding and running `wire_steps`. -/
macro "wire_total " n:ident xs:ident* " => " fn:ident : command =>
  `(@[step] theorem $n $xs* : $fn $xs* ⦃ fun _ => True ⦄ := by unfold $fn; wire_steps)

macro "wire_total " n:ident xs:ident* " => " fn:ident " by " t:tacticSeq : command =>
  `(@[step] theorem $n $xs* : $fn $xs* ⦃ fun _ => True ⦄ := by $t)

/-- Declare a `@[step]` totality lemma for an Aeneas `loop` via `loop.spec_decr_nat`. -/
macro "wire_loop " n:ident xs:ident* " => " fn:ident bd:ident " | " m:term : command =>
  `(@[step] theorem $n $xs* : $fn $xs* ⦃ fun _ => True ⦄ := by
    unfold $fn
    apply loop.spec_decr_nat (measure := $m) (inv := fun _ => True)
    · intro _ _; (try casesm* Prod _ _); (try dsimp only); unfold $bd; wire_steps
    · trivial)

macro "wire_loop " n:ident xs:ident* " => " fn:ident bd:ident " | " m:term " then " t:tactic : command =>
  `(@[step] theorem $n $xs* : $fn $xs* ⦃ fun _ => True ⦄ := by
    unfold $fn
    apply loop.spec_decr_nat (measure := $m) (inv := fun _ => True)
    · intro _ _; (try casesm* Prod _ _); (try dsimp only); unfold $bd; wire_steps; $t
    · trivial)

/-- Declare a `@[step]` totality lemma for a definitional `Clone::clone` implementation. -/
macro "clone_total " n:ident " => " fn:ident : command =>
  `(@[step] theorem $n x : $fn x ⦃ fun _ => True ⦄ := wp_of_ok rfl)

wire_total fits_total a b => codec.fits
wire_total mask_total a => codec.mask
wire_total BitReader.new_total a => codec.BitReader.new
wire_total BitReader.fail_total a b => codec.BitReader.fail
wire_total BitReader.reserve_total a b c => codec.BitReader.reserve
wire_loop BitReader.read_loop_total a b c d => codec.BitReader.read_loop codec.BitReader.read_loop.body | (fun (_, n, _) => n.val)
wire_total BitReader.read_total a b c => codec.BitReader.read
wire_total BitReader.bits_total a b c => codec.BitReader.bits
wire_total BitReader.close_total a b => codec.BitReader.close
wire_total BitWriter.new_total a => codec.BitWriter.new
wire_loop BitWriter.put_loop_total a b c d => codec.BitWriter.put_loop codec.BitWriter.put_loop.body | (fun (_, _, n) => n.val)
wire_total BitWriter.put_total a b c d => codec.BitWriter.put
wire_total BitWriter.write_total a b c d => codec.BitWriter.write
wire_total BitWriter.finish_total a b => codec.BitWriter.finish
wire_total suffix_total a b c d => codec.suffix
wire_total natural_total a b => codec.natural
wire_total decode_natural_total a b => codec.decode_natural
wire_loop log2_loop_total a b => codec.log2_loop codec.log2_loop.body | (fun (_, n) => n.val)
wire_total log2_total a => codec.log2
wire_total emit_nat_total a b c => codec.emit_nat
wire_total encode_natural_total a b c => codec.encode_natural
wire_total path_at_total a => codec.path_at
wire_loop lower_bound_loop_total a b c d => codec.lower_bound_loop codec.lower_bound_loop.body | (fun (_, _, n) => n.val)
wire_total lower_bound_total a => codec.lower_bound
wire_loop decode_core_jet_code_loop_total a b c d => codec.decode_core_jet_code_loop codec.decode_core_jet_code_loop.body | (fun (_, _, n) => n.val)
wire_total decode_core_jet_code_total a b c => codec.decode_core_jet_code
wire_loop encode_core_jet_code_loop_total a b c d => codec.encode_core_jet_code_loop codec.encode_core_jet_code_loop.body | (fun (_, _, n) => n.val)
wire_total encode_core_jet_code_total a b c d => codec.encode_core_jet_code
wire_loop digest_loop_total a b c d => codec.digest_loop codec.digest_loop.body | (fun (_, _, n) => n.val)
wire_total digest_total a b => codec.digest
wire_total child_total a b c => codec.child
wire_total read_tag_total a b => codec.read_tag
clone_total Profile.Insts.CoreCloneClone.clone_total => codec.Profile.Insts.CoreCloneClone.clone
wire_total network_chapters_total e => codec.network_chapters
wire_total encode_network_code_total a b c e => codec.encode_network_code
wire_total encode_bitcoin_jet_code_total a b c => codec.encode_bitcoin_jet_code
wire_total encode_elements_jet_code_total a b c => codec.encode_elements_jet_code

@[step] theorem network_code_total r d e : codec.network_code r d e ⦃ fun _ => True ⦄ := by
  obtain ⟨⟨i, r₁⟩, hi, _⟩ := WP.spec_imp_exists (BitReader.bits_total r d 1#u32)
  obtain ⟨⟨ch, r₂⟩, hc, _⟩ := WP.spec_imp_exists (natural_total r₁ d)
  obtain ⟨⟨_, r₃⟩, hn, _⟩ := WP.spec_imp_exists (natural_total r₂ d)
  obtain ⟨⟨_,_,_,_,_⟩, bounds, _⟩ := WP.spec_imp_exists (network_chapters_total e)
  simp only [codec.network_code, hi, hc, hn, bounds, bind_tc_ok, Std.uncurry]
  split
  · exact decode_core_jet_code_total _ _ _
  rcases ch with ⟨v⟩; split <;> cases he : r₃.error <;> wire_steps

wire_loop compare_code_loop_total a b c d e => codec.compare_code_loop codec.compare_code_loop.body | (fun (_, _, n) => n.val)
wire_total compare_code_total a b c d => codec.compare_code
wire_loop reject_network_code_loop_total a b c d e f g => codec.reject_network_code_loop codec.reject_network_code_loop.body | (fun (_, _, n, _) => n.val)
wire_total reject_network_code_total a b c d => codec.reject_network_code
wire_total decode_network_code_total a b e => codec.decode_network_code
wire_total decode_bitcoin_jet_code_total a b => codec.decode_bitcoin_jet_code
wire_total decode_elements_jet_code_total a b => codec.decode_elements_jet_code

@[step] theorem decode_jet_total r d p : codec.decode_jet r d p ⦃ fun _ => True ⦄ :=
  codec.Profile.rec (motive := fun q => codec.decode_jet r d q ⦃ fun _ => True ⦄)
    (decode_core_jet_code_total r d) (decode_bitcoin_jet_code_total r d) (decode_elements_jet_code_total r d) p

@[step] theorem encode_jet_total w o p i : codec.encode_jet w o p i ⦃ fun _ => True ⦄ :=
  codec.Profile.rec (motive := fun q => codec.encode_jet w o q i ⦃ fun _ => True ⦄)
    (fun net => encode_core_jet_code_total w o net i) (encode_bitcoin_jet_code_total w o i) (encode_elements_jet_code_total w o i) p

wire_total decode_record_total a b c d e f g => codec.decode_record
wire_total check_edges_total a b c => codec.check_edges
wire_loop canonical_loop_total a b c d e f => codec.canonical_loop codec.canonical_loop.body | (fun (_, _, _, n) => n.val)
wire_total canonical_total a b c => codec.canonical
wire_loop decode_profile_loop_total a b c d e f g h i => codec.decode_profile_loop codec.decode_profile_loop.body | (fun (_, _, _, n, _) => n.val)
wire_total decode_profile_total a b c d e f => codec.decode_profile
wire_total decode_wire_dag_total a b c d e f => codec.decode_wire_dag
wire_loop copy_span_loop_total a b c d e => codec.copy_span_loop codec.copy_span_loop.body | (fun (_, _, n, _) => n.val)
wire_total copy_span_total a b c d e => codec.copy_span
wire_total encode_record_total a b c d e f g h => codec.encode_record
wire_loop encode_profile_loop_total a b c d e f g h i => codec.encode_profile_loop codec.encode_profile_loop.body | (fun (_, _, n) => n.val)
wire_total encode_profile_total a b c d e f g => codec.encode_profile
wire_total encode_wire_dag_total a b c d e f g => codec.encode_wire_dag
wire_loop word_cmr_loop0_loop0_total a b c d => codec.word_cmr_loop0_loop0 codec.word_cmr_loop0_loop0.body | (fun (_, _, n) => n.val)
wire_loop word_cmr_loop0_total a b c d e f g => codec.word_cmr_loop0 codec.word_cmr_loop0.body | (fun (_, _, n) => n.val)
wire_loop word_cmr_loop1_total a b => codec.word_cmr_loop1 codec.word_cmr_loop1.body | (fun (_, n) => n.val)
wire_total word_cmr_total a b c => codec.word_cmr
wire_total BitHash.push_total a b => codec.BitHash.push
wire_total BitHash.finish_total a => codec.BitHash.finish
wire_loop hash_compact_value_and_materialize_loop0_loop0_total a b c => codec.hash_compact_value_and_materialize_loop0_loop0 codec.hash_compact_value_and_materialize_loop0_loop0.body | (fun (_, _, n) => n.val)
wire_loop hash_compact_value_and_materialize_loop0_total a b c d e f g h i j => codec.hash_compact_value_and_materialize_loop0 codec.hash_compact_value_and_materialize_loop0.body | (fun (_, _, _, _, _, _, _, n) => n.val)
wire_total hash_compact_value_and_materialize_total a b c d e f g => codec.hash_compact_value_and_materialize

end SimplicityCore.Verification.Codec
