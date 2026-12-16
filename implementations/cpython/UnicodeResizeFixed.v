From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells SizeDispatch SequenceCheck Payload UnicodeEmpty
  Release SharedCount SetSlot UnicodeJoinFrame UnicodeResizeGuard UnicodeResizeWorker
  UnicodeResizeValid.
Require SnakeEyes.CPython.UnicodeFromCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Fixed.
  Context `{!refinedcG Σ}.

  Theorem wp_client_resize_same client api e pv p nv n t flags :
    val_to_Z nv i64 = Some n -> feature flags (1 ≪ 28) = true -> 0 ≤ n ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_length_code api e -∗
    pointer_word pv p -∗ object_type p t -∗ type_flags t flags -∗ unicode_length p n -∗
    WP call_index client pv nv {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      pointer_word pv p ∗ object_type p t ∗ type_flags t flags ∗ unicode_length p n }}.
  Proof.
    iIntros (Hv Hflags Hn) "Hclient Hcode Hslot Hp Hflags Hlen".
    iApply (wp_client_resize_measured _ _ _ _ _ _ _ _ _ _ _ Hv Hflags Hn
      with "Hclient Hcode Hslot Hp Hflags Hlen"). iIntros "Hslot Hp Hflags Hlen".
    rewrite bool_decide_eq_true_2; last done. by iFrame.
  Qed.

  (* The old reference can be final. Its destructor receives the
     slot containing the empty singleton as well as the old fields. *)
  Theorem wp_client_resize_zero client api e pv p nv old t flags rt dealloc (Q : iProp Σ) :
    val_to_Z nv i64 = Some 0 -> feature flags (1 ≪ 28) = true -> 0 < old ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_length_code api e -∗
    fntbl_entry (uj_empty (ur_common e)) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    decrement_code (ur_dec e) dealloc -∗ pointer_word pv p -∗ object_type p t -∗
    type_flags t flags -∗ unicode_length p old -∗
    (pointer_word pv (empty_unicode rt) -∗ object_type p t -∗ type_flags t flags -∗
       unicode_length p old -∗ can_release dealloc p Q) -∗
    WP call_index client pv nv {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗ Q }}.
  Proof.
    iIntros (Hv Hflags Hold) "Hclient Hcode Hempty Hrt (%check & Hdec & Hbit)
      Hslot Hp Hflags Hlen Hnext".
    iApply (wp_client_resize_measured _ _ _ _ _ _ _ _ _ _ _ Hv Hflags (Z.le_refl 0)
      with "Hclient Hcode Hslot Hp Hflags Hlen"). iIntros "Hslot Hp Hflags Hlen".
    rewrite bool_decide_false; last lia. rewrite /ur_changed bool_decide_eq_true_2; last done.
    iPoseProof (wp_unicode_get_empty with "Hempty Hrt") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v ->).
    iExists (empty_unicode rt). iSplit; first done. iExists p. iFrame "Hslot".
    iIntros "Hslot". iApply (release_nonnull with "Hdec Hbit").
    iApply (can_release_mono with "(Hnext Hslot Hp Hflags Hlen)"). by iIntros "$".
  Qed.

  Theorem wp_client_resize_zero_shared client api e pv p nv old t flags rt dealloc refs :
    val_to_Z nv i64 = Some 0 -> feature flags (1 ≪ 28) = true -> 0 < old -> 1 < refs ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_length_code api e -∗
    fntbl_entry (uj_empty (ur_common e)) (UnicodeFromCode.impl_unicode_get_empty rt) -∗
    loc_in_bounds rt (ly_size UnicodeFromCode.struct_runtime) -∗
    decrement_code (ur_dec e) dealloc -∗ pointer_word pv p -∗ object_type p t -∗
    type_flags t flags -∗ unicode_length p old -∗ count_words p refs -∗
    WP call_index client pv nv {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
      pointer_word pv (empty_unicode rt) ∗ object_type p t ∗ type_flags t flags ∗
      unicode_length p old ∗ count_words p (shared_step refs) }}.
  Proof.
    iIntros (Hv Hflags Hold Hrefs) "Hclient Hcode Hempty Hrt Hdec Hslot Hp Hflags Hlen Hrefs".
    iApply (wp_client_resize_zero _ _ _ _ _ _ _ _ _ _ _ _ Hv Hflags Hold with
      "Hclient Hcode Hempty Hrt Hdec Hslot Hp Hflags Hlen").
    iIntros "Hslot Hp Hflags Hlen".
    iPoseProof (can_release_shared dealloc _ _ Hrefs with "Hrefs") as "Hrelease".
    iApply (can_release_mono with "Hrelease"). iIntros "Hstep". by iFrame.
  Qed.
End Fixed.
