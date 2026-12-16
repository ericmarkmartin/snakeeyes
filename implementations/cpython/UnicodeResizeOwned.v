From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Unary.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell GCHeader SequenceCheck UnicodeEmpty
  UnicodeJoinFrame UnicodeResizeGuard UnicodeResizeEntry UnicodeResizeWorker UnicodeResizeValid
  UnicodeMoveProbe UnicodeMoveLoan.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Owned.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* A final-owner client needs the complete type and length cells
     back after the checks to return the allocation to tp_free. *)
  Lemma wp_client_resize_owned client api e pv p nv n t flags old Φ :
    val_to_Z nv i64 = Some n -> feature flags (1 ≪ 28) = true -> 0 ≤ n ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_length_code api e -∗
    pointer_word pv p -∗ type_word p t -∗ type_flags t flags -∗
    loc_in_bounds p 40 -∗ integer_field (p +ₗ 16) i64 old -∗
    (pointer_word pv p -∗ type_word p t -∗ type_flags t flags -∗
      integer_field (p +ₗ 16) i64 old -∗
      if bool_decide (old = n) then Φ (i2v 0 i32) else ur_changed e pv p n Φ) -∗
    WP call_index client pv nv {{ Φ }}.
  Proof.
    iIntros (Hv Htext Hn) "Hclient ([Hfn Htype] & Hworker & Hlen) Hslot Hty Hflags #Hb Hold Hnext".
    iApply (wp_forward_index _ _ _ _ _ _ Hv with "Hclient").
    iApply (wp_PyUnicode_Resize _ _ _ _ _ _ Hv with "Hfn").
    iApply (ur_checked_request _ _ _ _ (type_word p t ∗ type_flags t flags)%I
      (feature flags (1 ≪ 28)) with "[Htype] Hslot [$Hty $Hflags]"); first by iApply um_operand.
    iIntros "Hslot [Hty Hflags]". rewrite Htext (bool_decide_eq_false_2 (n < 0)); last lia.
    iIntros (v Hnv). iApply (wp_unicode_resize _ _ _ _ _ _ Hnv with "Hworker").
    iExists p, old, (loc_in_bounds p 40 ∗ integer_field (p +ₗ 16) i64 old)%I.
    iFrame "Hslot Hb Hold". iSplitL "Hlen"; first by iApply um_length_word.
    iIntros "Hslot [_ Hold]". by iApply ("Hnext" with "Hslot Hty Hflags Hold").
  Qed.

  Lemma wp_client_resize_zero_owned client api e pv p nv old t flags rt (Q : iProp Σ) :
    val_to_Z nv i64 = Some 0 -> feature flags (1 ≪ 28) = true -> 0 < old ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_length_code api e -∗
    fntbl_entry (uj_empty (ur_common e)) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    pointer_word pv p -∗ type_word p t -∗ type_flags t flags -∗
    loc_in_bounds p 40 -∗ integer_field (p +ₗ 16) i64 old -∗
    (pointer_word pv (empty_unicode rt) -∗ type_word p t -∗ type_flags t flags -∗
      integer_field (p +ₗ 16) i64 old -∗ WP call_ptr (ur_dec e) p {{ _, Q }}) -∗
    WP call_index client pv nv {{ v, ⌜v = i2v 0 i32⌝ ∗ Q }}.
  Proof.
    iIntros (Hv Htext Hn) "Hclient Hcode Hempty Hrt Hslot Hty Hflags Hb Hold Hnext".
    iApply (wp_client_resize_owned _ _ _ _ _ _ _ _ _ _ _ Hv Htext (Z.le_refl 0) with
      "Hclient Hcode Hslot Hty Hflags Hb Hold").
    iIntros "Hslot Hty Hflags Hold". rewrite bool_decide_false; last lia.
    rewrite /ur_changed bool_decide_eq_true_2; last done.
    iPoseProof (wp_unicode_get_empty with "Hempty Hrt") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v ->).
    iExists (empty_unicode rt). iSplit; first done. iExists p. iFrame "Hslot".
    iIntros "Hslot". iApply (wp_wand with "(Hnext Hslot Hty Hflags Hold)").
    by iIntros (r) "$".
  Qed.
End Owned.
