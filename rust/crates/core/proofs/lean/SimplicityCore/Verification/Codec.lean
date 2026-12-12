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

-- Forget intermediate values at a bind. In particular, a checked Rust
-- error is an ordinary continuation value, never a failure of RustM.
theorem bind_total {α β : Type} {m : RustM α} {k : α → RustM β} {Q : WP.Post β}
    (h : m ⦃ fun _ => True ⦄) (next : ∀ x, k x ⦃ Q ⦄) :
    (m >>= k) ⦃ Q ⦄ := by
  obtain ⟨x, hx, _⟩ := WP.spec_imp_exists h
  rw [hx, bind_tc_ok]
  exact next x

theorem masked_lt (x : Std.U32) (m : Std.U32) : (x &&& m).val ≤ m.val := by
  change (x.bv &&& m.bv).toNat ≤ m.bv.toNat
  rw [BitVec.toNat_and]
  exact Nat.and_le_right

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

@[step] theorem fits_total
    (bytes : Std.Usize) («end» : Std.U64) :
    codec.fits bytes «end» ⦃ fun _ => True ⦄ := by
  unfold codec.fits
  wire_steps

@[step] theorem mask_total
    (pos : Std.U64) :
    codec.mask pos ⦃ fun _ => True ⦄ := by
  unfold codec.mask
  wire_steps

@[step] theorem BitReader.new_total
    (pos : Std.U64) :
    codec.BitReader.new pos ⦃ fun _ => True ⦄ := by
  unfold codec.BitReader.new
  wire_steps

@[step] theorem BitReader.fail_total
    (self : codec.BitReader) (err : codec.CodecError) :
    codec.BitReader.fail self err ⦃ fun _ => True ⦄ := by
  unfold codec.BitReader.fail
  wire_steps

@[step] theorem BitReader.reserve_total
    (self : codec.BitReader) (n : Std.U32) (data : Slice Std.U8) :
    codec.BitReader.reserve self n data ⦃ fun _ => True ⦄ := by
  unfold codec.BitReader.reserve
  wire_steps

@[step] theorem BitReader.read_loop_total
    (i : Std.U64) (data : Slice Std.U8) (width : Std.U32) (v : Std.U32) :
    codec.BitReader.read_loop i data width v ⦃ fun _ => True ⦄ := by
  unfold codec.BitReader.read_loop
  apply loop.spec_decr_nat (measure := fun (_, n, _) => n.val) (inv := fun _ => True)
  · rintro ⟨i, width, v⟩ _
    unfold codec.BitReader.read_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem BitReader.read_total
    (self : codec.BitReader) (data : Slice Std.U8) (width : Std.U32) :
    codec.BitReader.read self data width ⦃ fun _ => True ⦄ := by
  unfold codec.BitReader.read
  wire_steps

@[step] theorem BitReader.bits_total
    (self : codec.BitReader) (data : Slice Std.U8) (width : Std.U32) :
    codec.BitReader.bits self data width ⦃ fun _ => True ⦄ := by
  unfold codec.BitReader.bits
  wire_steps

@[step] theorem BitReader.close_total
    (self : codec.BitReader) (data : Slice Std.U8) :
    codec.BitReader.close self data ⦃ fun _ => True ⦄ := by
  unfold codec.BitReader.close
  wire_steps

@[step] theorem BitWriter.new_total
    (pos : Std.U64) :
    codec.BitWriter.new pos ⦃ fun _ => True ⦄ := by
  unfold codec.BitWriter.new
  wire_steps

@[step] theorem BitWriter.put_loop_total
    (i : Std.U64) (data : Slice Std.U8) (v : Std.U32) (width : Std.U32) :
    codec.BitWriter.put_loop i data v width ⦃ fun _ => True ⦄ := by
  unfold codec.BitWriter.put_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨i, data, width⟩ _
    unfold codec.BitWriter.put_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem BitWriter.put_total
    (self : codec.BitWriter) (data : Slice Std.U8) (v : Std.U32)
    (width : Std.U32) :
    codec.BitWriter.put self data v width ⦃ fun _ => True ⦄ := by
  unfold codec.BitWriter.put
  wire_steps

@[step] theorem BitWriter.write_total
    (self : codec.BitWriter) (data : Slice Std.U8) (v : Std.U32)
    (width : Std.U32) :
    codec.BitWriter.write self data v width ⦃ fun _ => True ⦄ := by
  unfold codec.BitWriter.write
  wire_steps

@[step] theorem BitWriter.finish_total
    (self : codec.BitWriter) (data : Slice Std.U8) :
    codec.BitWriter.finish self data ⦃ fun _ => True ⦄ := by
  unfold codec.BitWriter.finish
  wire_steps

@[step] theorem suffix_total
    (r : codec.BitReader) (data : Slice Std.U8) (n : Std.U32) (limit : Std.U32) :
    codec.suffix r data n limit ⦃ fun _ => True ⦄ := by
  unfold codec.suffix
  wire_steps

@[step] theorem natural_total
    (r : codec.BitReader) (data : Slice Std.U8) :
    codec.natural r data ⦃ fun _ => True ⦄ := by
  unfold codec.natural
  wire_steps

@[step] theorem decode_natural_total
    (r : codec.BitReader) (data : Slice Std.U8) :
    codec.decode_natural r data ⦃ fun _ => True ⦄ := by
  unfold codec.decode_natural
  wire_steps

@[step] theorem log2_loop_total
    (n : Std.U32) (left : Std.U32) :
    codec.log2_loop n left ⦃ fun _ => True ⦄ := by
  unfold codec.log2_loop
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
  · rintro ⟨n, left⟩ _
    unfold codec.log2_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem log2_total
    (n : Std.U32) :
    codec.log2 n ⦃ fun _ => True ⦄ := by
  unfold codec.log2
  wire_steps

@[step] theorem emit_nat_total
    (w : codec.BitWriter) (data : Slice Std.U8) (n : Std.U32) :
    codec.emit_nat w data n ⦃ fun _ => True ⦄ := by
  unfold codec.emit_nat
  wire_steps

@[step] theorem encode_natural_total
    (w : codec.BitWriter) (data : Slice Std.U8) (n : Std.U32) :
    codec.encode_natural w data n ⦃ fun _ => True ⦄ := by
  unfold codec.encode_natural
  wire_steps

@[step] theorem path_at_total
    (i : Std.U32) :
    codec.path_at i ⦃ fun _ => True ⦄ := by
  unfold codec.path_at
  wire_steps

@[step] theorem lower_bound_loop_total
    («prefix» : Std.U32) (lo : Std.U32) (hi : Std.U32) (steps : Std.U32) :
    codec.lower_bound_loop «prefix» lo hi steps ⦃ fun _ => True ⦄ := by
  unfold codec.lower_bound_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨lo, hi, steps⟩ _
    unfold codec.lower_bound_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem lower_bound_total
    («prefix» : Std.U32) :
    codec.lower_bound «prefix» ⦃ fun _ => True ⦄ := by
  unfold codec.lower_bound
  wire_steps

@[step] theorem decode_core_jet_code_loop_total
    (r : codec.BitReader) (data : Slice Std.U8) («prefix» : Std.U32)
    (depth : Std.U32) :
    codec.decode_core_jet_code_loop r data «prefix» depth ⦃ fun _ => True ⦄ := by
  unfold codec.decode_core_jet_code_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨r, «prefix», depth⟩ _
    unfold codec.decode_core_jet_code_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem decode_core_jet_code_total
    (r : codec.BitReader) (data : Slice Std.U8) (leading_zero : Bool) :
    codec.decode_core_jet_code r data leading_zero ⦃ fun _ => True ⦄ := by
  unfold codec.decode_core_jet_code
  wire_steps

@[step] theorem encode_core_jet_code_loop_total
    (w : codec.BitWriter) (data : Slice Std.U8) (row : Std.U32) (depth : Std.U32) :
    codec.encode_core_jet_code_loop w data row depth ⦃ fun _ => True ⦄ := by
  unfold codec.encode_core_jet_code_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨w, data, depth⟩ _
    unfold codec.encode_core_jet_code_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem encode_core_jet_code_total
    (w : codec.BitWriter) (data : Slice Std.U8) (leading_zero : Bool)
    (id : Std.U32) :
    codec.encode_core_jet_code w data leading_zero id ⦃ fun _ => True ⦄ := by
  unfold codec.encode_core_jet_code
  wire_steps

@[step] theorem digest_loop_total
    (r : codec.BitReader) (data : Slice Std.U8) (d : Array Std.U8 32#usize)
    (left : Std.U32) :
    codec.digest_loop r data d left ⦃ fun _ => True ⦄ := by
  unfold codec.digest_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨r, d, left⟩ _
    unfold codec.digest_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem digest_total
    (r : codec.BitReader) (data : Slice Std.U8) :
    codec.digest r data ⦃ fun _ => True ⦄ := by
  unfold codec.digest
  wire_steps

@[step] theorem child_total
    (r : codec.BitReader) (data : Slice Std.U8) (i : Std.U32) :
    codec.child r data i ⦃ fun _ => True ⦄ := by
  unfold codec.child
  wire_steps

@[step] theorem read_tag_total (r : codec.BitReader) (data : Slice Std.U8) :
    codec.read_tag r data ⦃ fun _ => True ⦄ := by
  unfold codec.read_tag
  wire_steps

@[step] theorem Profile.Insts.CoreCloneClone.clone_total
    (self : codec.Profile) :
    codec.Profile.Insts.CoreCloneClone.clone self ⦃ fun _ => True ⦄ := by
  exact WP.exists_imp_spec ⟨_, rfl, trivial⟩

@[step] theorem encode_bitcoin_jet_code_total
    (w : codec.BitWriter) (data : Slice Std.U8) (id : Std.U32) :
    codec.encode_bitcoin_jet_code w data id ⦃ fun _ => True ⦄ := by
  unfold codec.encode_bitcoin_jet_code
  wire_steps

@[step] theorem bitcoin_code_total
    (r : codec.BitReader) (data : Slice Std.U8) :
    codec.bitcoin_code r data ⦃ fun _ => True ⦄ := by
  obtain ⟨⟨i,r₁⟩,hi,_⟩ := WP.spec_imp_exists (BitReader.bits_total r data 1#u32)
  obtain ⟨⟨ch,r₂⟩,hc,_⟩ := WP.spec_imp_exists (natural_total r₁ data)
  obtain ⟨⟨n,r₃⟩,hn,_⟩ := WP.spec_imp_exists (natural_total r₂ data)
  simp only [codec.bitcoin_code,hi,hc,hn,bind_tc_ok,Std.uncurry]
  split
  · exact decode_core_jet_code_total _ _ _
  rcases ch with ⟨v⟩
  split <;> cases he : r₃.error <;> wire_steps

@[step] theorem encode_elements_jet_code_total
    (w : codec.BitWriter) (data : Slice Std.U8) (id : Std.U32) :
    codec.encode_elements_jet_code w data id ⦃ fun _ => True ⦄ := by
  unfold codec.encode_elements_jet_code
  wire_steps

@[step] theorem elements_code_total
    (r : codec.BitReader) (data : Slice Std.U8) :
    codec.elements_code r data ⦃ fun _ => True ⦄ := by
  obtain ⟨⟨i,r₁⟩,hi,_⟩ := WP.spec_imp_exists (BitReader.bits_total r data 1#u32)
  obtain ⟨⟨ch,r₂⟩,hc,_⟩ := WP.spec_imp_exists (natural_total r₁ data)
  obtain ⟨⟨n,r₃⟩,hn,_⟩ := WP.spec_imp_exists (natural_total r₂ data)
  simp only [codec.elements_code,hi,hc,hn,bind_tc_ok,Std.uncurry]
  split
  · exact decode_core_jet_code_total _ _ _
  rcases ch with ⟨v⟩
  split <;> cases he : r₃.error <;> wire_steps

@[step] theorem compare_code_loop_total
    (data : Slice Std.U8) (buf : Array Std.U8 4#usize) (a : codec.BitReader)
    (b : codec.BitReader) (left : Std.U32) :
    codec.compare_code_loop data buf a b left ⦃ fun _ => True ⦄ := by
  unfold codec.compare_code_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨a, b, left⟩ _
    unfold codec.compare_code_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem compare_code_total
    (data : Slice Std.U8) (start : Std.U64) (rank : Std.U32) (elements : Bool) :
    codec.compare_code data start rank elements ⦃ fun _ => True ⦄ := by
  unfold codec.compare_code
  wire_steps

@[step] theorem reject_network_code_loop_total
    (data : Slice Std.U8) (start : Std.U64) (elements : Bool) (lo : Std.U32) (hi : Std.U32)
    (steps : Std.U32) (best : Std.U32) :
    codec.reject_network_code_loop data start elements lo hi steps best ⦃ fun _ => True ⦄ := by
  unfold codec.reject_network_code_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n, _) => n.val) (inv := fun _ => True)
  · rintro ⟨lo, hi, steps, best⟩ _
    unfold codec.reject_network_code_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem reject_network_code_total
    (r : codec.BitReader) (data : Slice Std.U8) (start : Std.U64) (elements : Bool) :
    codec.reject_network_code r data start elements ⦃ fun _ => True ⦄ := by
  unfold codec.reject_network_code
  wire_steps

@[step] theorem decode_bitcoin_jet_code_total
    (r : codec.BitReader) (data : Slice Std.U8) :
    codec.decode_bitcoin_jet_code r data ⦃ fun _ => True ⦄ := by
  unfold codec.decode_bitcoin_jet_code
  wire_steps

@[step] theorem decode_elements_jet_code_total
    (r : codec.BitReader) (data : Slice Std.U8) :
    codec.decode_elements_jet_code r data ⦃ fun _ => True ⦄ := by
  unfold codec.decode_elements_jet_code
  wire_steps

@[step] theorem decode_jet_total
    (r : codec.BitReader) (data : Slice Std.U8) (profile : codec.Profile) :
    codec.decode_jet r data profile ⦃ fun _ => True ⦄ := by
  exact codec.Profile.rec (motive := fun q => codec.decode_jet r data q ⦃ fun _ => True ⦄)
    (fun net => decode_core_jet_code_total r data net)
    (decode_bitcoin_jet_code_total r data) (decode_elements_jet_code_total r data) profile

@[step] theorem encode_jet_total
    (w : codec.BitWriter) (out : Slice Std.U8) (profile : codec.Profile)
    (id : Std.U32) :
    codec.encode_jet w out profile id ⦃ fun _ => True ⦄ := by
  exact codec.Profile.rec (motive := fun q => codec.encode_jet w out q id ⦃ fun _ => True ⦄)
    (fun net => encode_core_jet_code_total w out net id)
    (encode_bitcoin_jet_code_total w out id) (encode_elements_jet_code_total w out id) profile

@[step] theorem decode_record_total
    (r : codec.BitReader) (data : Slice Std.U8) (mode : codec.Mode)
    (network : codec.Profile) (i : Std.U32) (hidden : Slice (Array Std.U8 32#usize))
    (used : Std.U32) :
    codec.decode_record r data mode network i hidden used ⦃ fun _ => True ⦄ := by
  unfold codec.decode_record
  wire_steps

@[step] theorem check_edges_total
    (wire : Slice codec.WireNode) (i : Std.U32) (n : codec.WireNode) :
    codec.check_edges wire i n ⦃ fun _ => True ⦄ := by
  unfold codec.check_edges
  wire_steps

@[step] theorem canonical_loop_total
    (wire : Slice codec.WireNode) (count : Std.U32) (stack : Slice Std.U32)
    (sp : Std.U32) (next : Std.U32) (steps : Std.U32) :
    codec.canonical_loop wire count stack sp next steps ⦃ fun _ => True ⦄ := by
  unfold codec.canonical_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨stack, sp, next, steps⟩ _
    unfold codec.canonical_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem canonical_total
    (wire : Slice codec.WireNode) (count : Std.U32) (stack : Slice Std.U32) :
    codec.canonical wire count stack ⦃ fun _ => True ⦄ := by
  unfold codec.canonical
  wire_steps

@[step] theorem decode_profile_loop_total
    (data : Slice Std.U8) (mode : codec.Mode) (leading_zero : codec.Profile)
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (r : codec.BitReader) (count : Std.U32) (left : Std.U32) (used : Std.U32) :
    codec.decode_profile_loop data mode leading_zero wire hidden r count left used ⦃ fun _ => True ⦄ := by
  unfold codec.decode_profile_loop
  apply loop.spec_decr_nat (measure := fun (_, _, _, n, _) => n.val) (inv := fun _ => True)
  · rintro ⟨wire, hidden, r, left, used⟩ _
    unfold codec.decode_profile_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem decode_profile_total
    (data : Slice Std.U8) (mode : codec.Mode) (profile : codec.Profile)
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (stack : Slice Std.U32) :
    codec.decode_profile data mode profile wire hidden stack ⦃ fun _ => True ⦄ := by
  unfold codec.decode_profile
  wire_steps

@[step] theorem decode_wire_dag_total
    (data : Slice Std.U8) (mode : codec.Mode) (leading_zero : Bool)
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (stack : Slice Std.U32) :
    codec.decode_wire_dag data mode leading_zero wire hidden stack ⦃ fun _ => True ⦄ := by
  unfold codec.decode_wire_dag
  wire_steps

@[step] theorem copy_span_loop_total
    (w : codec.BitWriter) (out : Slice Std.U8) (data : Slice Std.U8)
    (width : Std.U32) (r : codec.BitReader) :
    codec.copy_span_loop w out data width r ⦃ fun _ => True ⦄ := by
  unfold codec.copy_span_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n, _) => n.val) (inv := fun _ => True)
  · rintro ⟨w, out, width, r⟩ _
    unfold codec.copy_span_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem copy_span_total
    (w : codec.BitWriter) (out : Slice Std.U8) (data : Slice Std.U8)
    (pos : Std.U32) (width : Std.U32) :
    codec.copy_span w out data pos width ⦃ fun _ => True ⦄ := by
  unfold codec.copy_span
  wire_steps

@[step] theorem encode_record_total
    (w : codec.BitWriter) (out : Slice Std.U8) (data : Slice Std.U8)
    (hidden : Slice (Array Std.U8 32#usize)) (mode : codec.Mode) (network : codec.Profile)
    (i : Std.U32) (n : codec.WireNode) :
    codec.encode_record w out data hidden mode network i n ⦃ fun _ => True ⦄ := by
  unfold codec.encode_record
  wire_steps

@[step] theorem encode_profile_loop_total
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (data : Slice Std.U8) (mode : codec.Mode) (leading_zero : codec.Profile)
    (out : Slice Std.U8) (count : Std.U32) (w : codec.BitWriter) (left : Std.U32) :
    codec.encode_profile_loop wire hidden data mode leading_zero out count w left ⦃ fun _ => True ⦄ := by
  unfold codec.encode_profile_loop
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨out, w, left⟩ _
    unfold codec.encode_profile_loop.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem encode_profile_total
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (data : Slice Std.U8) (mode : codec.Mode) (profile : codec.Profile)
    (stack : Slice Std.U32) (out : Slice Std.U8) :
    codec.encode_profile wire hidden data mode profile stack out ⦃ fun _ => True ⦄ := by
  unfold codec.encode_profile
  wire_steps

@[step] theorem encode_wire_dag_total
    (wire : Slice codec.WireNode) (hidden : Slice (Array Std.U8 32#usize))
    (data : Slice Std.U8) (mode : codec.Mode) (leading_zero : Bool)
    (stack : Slice Std.U32) (out : Slice Std.U8) :
    codec.encode_wire_dag wire hidden data mode leading_zero stack out ⦃ fun _ => True ⦄ := by
  unfold codec.encode_wire_dag
  wire_steps

@[step] theorem word_cmr_loop0_loop0_total
    (tree : Array (Array Std.U8 32#usize) 32#usize) (i : Std.U32)
    (h : Array Std.U8 32#usize) (levels : Std.U32) :
    codec.word_cmr_loop0_loop0 tree i h levels ⦃ fun _ => True ⦄ := by
  unfold codec.word_cmr_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨i, h, levels⟩ _
    unfold codec.word_cmr_loop0_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem word_cmr_loop0_total
    (word_bits : Slice Std.U8) (width : Std.U32) (r : codec.BitReader)
    (zero : Array Std.U8 32#usize) (one : Array Std.U8 32#usize)
    (tree : Array (Array Std.U8 32#usize) 32#usize) (left : Std.U32) :
    codec.word_cmr_loop0 word_bits width r zero one tree left ⦃ fun _ => True ⦄ := by
  unfold codec.word_cmr_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨r, tree, left⟩ _
    unfold codec.word_cmr_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem word_cmr_loop1_total
    (t : Array Std.U8 32#usize) (depth : Std.U32) :
    codec.word_cmr_loop1 t depth ⦃ fun _ => True ⦄ := by
  unfold codec.word_cmr_loop1
  apply loop.spec_decr_nat (measure := fun (_, n) => n.val) (inv := fun _ => True)
  · rintro ⟨t, depth⟩ _
    unfold codec.word_cmr_loop1.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem word_cmr_total
    (n : Std.U32) (word_bits : Slice Std.U8) (bit_off : Std.U32) :
    codec.word_cmr n word_bits bit_off ⦃ fun _ => True ⦄ := by
  unfold codec.word_cmr
  wire_steps

@[step] theorem BitHash.push_total
    (self : codec.BitHash) (bit : Std.U32) :
    codec.BitHash.push self bit ⦃ fun _ => True ⦄ := by
  unfold codec.BitHash.push
  wire_steps

@[step] theorem BitHash.finish_total
    (self : codec.BitHash) :
    codec.BitHash.finish self ⦃ fun _ => True ⦄ := by
  unfold codec.BitHash.finish
  wire_steps

@[step] theorem hash_compact_value_and_materialize_loop0_loop0_total
    (w : codec.BitWriter) (witness_bits : Slice Std.U8) (pad : Std.U32) :
    codec.hash_compact_value_and_materialize_loop0_loop0 w witness_bits pad ⦃ fun _ => True ⦄ := by
  unfold codec.hash_compact_value_and_materialize_loop0_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨w, witness_bits, pad⟩ _
    unfold codec.hash_compact_value_and_materialize_loop0_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem hash_compact_value_and_materialize_loop0_total
    (r : codec.BitReader) (compact : Slice Std.U8) (tys : Slice types.TyEntry)
    (stack : Slice Std.U32) (w : codec.BitWriter) (witness_bits : Slice Std.U8)
    (h : codec.BitHash) (cur : Std.U32) (sp : Std.U32) (steps : Std.U64) :
    codec.hash_compact_value_and_materialize_loop0 r compact tys stack w witness_bits h cur sp steps ⦃ fun _ => True ⦄ := by
  unfold codec.hash_compact_value_and_materialize_loop0
  apply loop.spec_decr_nat (measure := fun (_, _, _, _, _, _, _, n) => n.val) (inv := fun _ => True)
  · rintro ⟨r, stack, w, witness_bits, h, cur, sp, steps⟩ _
    unfold codec.hash_compact_value_and_materialize_loop0.body
    dsimp only
    wire_steps
  · trivial

@[step] theorem hash_compact_value_and_materialize_total
    (r : codec.BitReader) (compact : Slice Std.U8) (tys : Slice types.TyEntry)
    (ty : Std.U32) (stack : Slice Std.U32) (w : codec.BitWriter)
    (witness_bits : Slice Std.U8) :
    codec.hash_compact_value_and_materialize r compact tys ty stack w witness_bits ⦃ fun _ => True ⦄ := by
  unfold codec.hash_compact_value_and_materialize
  wire_steps

end SimplicityCore.Verification.Codec
