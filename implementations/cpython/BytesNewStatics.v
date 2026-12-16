From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import IndexError ASCIIMask BytesNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition bytes_empty_expr (rt : loc) :=
  (((((Val rt at{struct_runtime} "static_objects")
    at{struct__Py_static_objects} "singletons") at{struct_bytes_singletons} "bytes_empty")
    at{struct_bytesobject} "ob_base") at{struct_varobject} "ob_base")%E.

Definition bytes_empty (rt : loc) :=
  ((((rt at{struct_runtime}ₗ "static_objects")
    at{struct__Py_static_objects}ₗ "singletons") at{struct_bytes_singletons}ₗ "bytes_empty")
    at{struct_bytesobject}ₗ "ob_base") at{struct_varobject}ₗ "ob_base".

Definition bytes_chars_expr (rt : loc) :=
  (((Val rt at{struct_runtime} "static_objects") at{struct__Py_static_objects} "singletons")
    at{struct_bytes_singletons} "bytes_characters")%E.

Definition bytes_chars (rt : loc) :=
  ((rt at{struct_runtime}ₗ "static_objects") at{struct__Py_static_objects}ₗ "singletons")
    at{struct_bytes_singletons}ₗ "bytes_characters".

Definition bytes_char rt b := bytes_chars rt offset{struct_bytes_character}ₗ (byte_val b).

Section Statics.
  Context `{!refinedcG Σ}.

  Lemma read_bytes_empty rt :
    loc_in_bounds rt (ly_size struct_runtime) -∗
    subobject (bytes_empty_expr rt) (bytes_empty rt) struct__object.
  Proof.
    iIntros "#Hrt". rewrite /bytes_empty_expr /bytes_empty.
    do 5 (iApply read_subobject; first by eexists).
    iIntros "!>" (Φ) "HΦ". iApply @wp_value. by iApply "HΦ".
  Qed.

  Lemma read_bytes_chars rt :
    loc_in_bounds rt (ly_size struct_runtime) -∗
    subobject (bytes_chars_expr rt) (bytes_chars rt) (mk_array_layout struct_bytes_character 256).
  Proof.
    iIntros "#Hrt". rewrite /bytes_chars_expr /bytes_chars.
    do 3 (iApply read_subobject; first by eexists).
    iIntros "!>" (Φ) "HΦ". iApply @wp_value. by iApply "HΦ".
  Qed.

  Lemma bytes_char_bounds rt b :
    loc_in_bounds (bytes_chars rt) (ly_size (mk_array_layout struct_bytes_character 256)) -∗
    loc_in_bounds (bytes_char rt b) (ly_size struct_bytes_character).
  Proof.
    iIntros "Harray". rewrite /bytes_char /offset_loc.
    have Hb := byte_in_range b.
    iApply (loc_in_bounds_offset with "Harray"); first done.
    - change ((bytes_chars rt).2 ≤ (bytes_chars rt).2 + 48 * byte_val b). lia.
    - change ((bytes_chars rt).2 + 48 * byte_val b + 48 ≤ (bytes_chars rt).2 + 12288). lia.
  Qed.

  Lemma wp_bytes_char rt b v (Φ : val -> iProp Σ) :
    val_to_Z v i32 = Some (byte_val b) ->
    loc_in_bounds rt (ly_size struct_runtime) -∗ Φ (val_of_loc (bytes_char rt b)) -∗
    WP ((bytes_chars_expr rt) at_offset{struct_bytes_character, PtrOp, IntOp i32} (Val v))%E {{ Φ }}.
  Proof.
    iIntros (Hv) "#Hrt HΦ".
    iPoseProof (read_bytes_chars with "Hrt") as "#Harray".
    iApply wp_right_operand. iApply "Harray". iIntros "#Hslots".
    iApply (wp_ptr_offset _ _ _ _ _ (byte_val b)); [apply val_to_of_loc|done| |by iNext].
    iDestruct (bytes_char_bounds _ b with "Hslots") as "#Hslot".
    iApply (loc_in_bounds_shorten with "Hslot"). lia.
  Qed.
End Statics.
