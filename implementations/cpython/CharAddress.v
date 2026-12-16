From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import IndexError UnicodeCharCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* ch < 128 selects the 48-byte ASCII record. The second array uses
   64-byte records and is indexed by ch - 128. *)
Definition char_field (high : bool) := if high then "latin1" else "ascii".
Definition char_record (high : bool) := if high then struct_latin1_record else struct_ascii_record.

Definition char_array_expr (rt : loc) high :=
  ((((Val rt at{struct_runtime} "static_objects") at{struct_statics} "singletons")
    at{struct_singletons} "strings") at{struct__Py_global_strings} (char_field high))%E.

Definition char_array (rt : loc) high :=
  (((rt at{struct_runtime}ₗ "static_objects") at{struct_statics}ₗ "singletons")
    at{struct_singletons}ₗ "strings") at{struct__Py_global_strings}ₗ (char_field high).

Definition char_slot rt high i := char_array rt high offset{char_record high}ₗ i.
Definition char_cache rt n :=
  if decide (n < 128) then char_slot rt false n else char_slot rt true (n - 128).

Section Address.
  Context `{!refinedcG Σ}.

  Lemma read_char_array rt high :
    loc_in_bounds rt (ly_size struct_runtime) -∗
    subobject (char_array_expr rt high) (char_array rt high)
      (mk_array_layout (char_record high) 128).
  Proof.
    iIntros "#Hrt". rewrite /char_array_expr /char_array.
    iApply read_subobject; first by destruct high; eexists.
    do 3 (iApply read_subobject; first by eexists).
    iIntros "!>" (Φ) "HΦ". iApply @wp_value. by iApply "HΦ".
  Qed.

  Lemma char_slot_bounds rt high i :
    0 ≤ i < 128 ->
    loc_in_bounds (char_array rt high) (ly_size (mk_array_layout (char_record high) 128)) -∗
    loc_in_bounds (char_slot rt high i) (ly_size (char_record high)).
  Proof.
    iIntros (Hi) "Harray". rewrite /char_slot /offset_loc.
    iApply (loc_in_bounds_offset with "Harray"); first done.
    - change ((char_array rt high).2 ≤ (char_array rt high).2 +
        Z.of_nat (ly_size (char_record high)) * i). nia.
    - change ((char_array rt high).2 + Z.of_nat (ly_size (char_record high)) * i +
        Z.of_nat (ly_size (char_record high)) ≤ (char_array rt high).2 +
        Z.of_nat (ly_size (char_record high) * 128)%nat).
      rewrite Nat2Z.inj_mul. nia.
  Qed.

  Lemma wp_char_slot rt high i it v (Φ : val -> iProp Σ) :
    val_to_Z v it = Some i -> 0 ≤ i < 128 ->
    loc_in_bounds rt (ly_size struct_runtime) -∗
    Φ (val_of_loc (char_slot rt high i)) -∗
    WP ((char_array_expr rt high) at_offset{char_record high, PtrOp, IntOp it} (Val v))%E {{ Φ }}.
  Proof.
    iIntros (Hv Hi) "#Hrt HΦ".
    iPoseProof (read_char_array _ high with "Hrt") as "#Harray".
    iApply wp_right_operand. iApply "Harray". iIntros "#Hbytes".
    iApply (wp_ptr_offset _ _ _ _ _ i); [apply val_to_of_loc|done| |by iNext].
    iDestruct (char_slot_bounds _ _ _ Hi with "Hbytes") as "#Hslot".
    iApply (loc_in_bounds_shorten with "Hslot"). lia.
  Qed.
End Address.
