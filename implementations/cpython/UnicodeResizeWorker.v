From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import IntegerCell Probe UnicodeJoinFrame UnicodeAppendWidths
  UnicodeResizeGuard UnicodeResizeEntry UnicodeResizeFrame UnicodeResizeStart
  UnicodeResizeSwap UnicodeResizeMove.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Resize.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition ur_positive e pv p n Φ :=
    (∃ P edit, reads_flag P (call_ptr (ur_modifiable e) p) edit ∗ P ∗
      (P -∗ if edit then ur_writable e pv p n Φ
            else ur_call (ur_copy e) p n (ur_copied e pv Φ)))%I.

  Definition ur_changed e pv p n Φ :=
    if bool_decide (n = 0) then ur_shrink_zero e pv Φ else ur_positive e pv p n Φ.

  Definition ur_resize e pv n Φ :=
    ur_measure (ur_common e) pv n (λ p, ur_changed e pv p n Φ) Φ.

  Lemma wps_ur_positive e s pv p n Φ :
    ur_saved s pv p n -∗ ur_temps s -∗ ur_positive e pv p n Φ -∗
    WPs Goto "#2" {{ ur_blocks e s, ur_post s Φ }}.
  Proof.
    iIntros "(Ha & Hb & Hp & Ho) Htemps (%P & %edit & #Hread & HP & Hnext)".
    iPoseProof (ua_local _ (ur_left s) p P i32 (bool_to_Z edit) with "Hread") as "#Hcheck".
    indexed_jump. wps_bind. iApply wp_right_operand.
    iApply ("Hcheck" with "[$Hp $HP]"). iIntros (v Hv) "[Hp HP]".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z edit)); [done|done|]. iNext.
    iSpecialize ("Hnext" with "HP"). destruct edit.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump.
      by iApply (wps_ur_writable _ _ pv p n with "[$Ha $Hb $Hp $Ho] Htemps Hnext").
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_ur_copy _ _ pv p n with "[$Ha $Hb $Hp $Ho] Htemps Hnext").
  Qed.

  (* The implementation tests equality, zero, modifiability, and
     compactness in order. Both replacement branches call Py_SETREF. *)
  Theorem wp_unicode_resize api e pv nv n Φ :
    val_to_Z nv i64 = Some n ->
    fntbl_entry api (ur_worker_body e) -∗ ur_resize e pv n Φ -∗ WP call_index api pv nv {{ Φ }}.
  Proof.
    iIntros (Hnv) "Hapi Hresize". iApply (wp_ur_start _ _ _ _ _ _ _ Hnv with "Hapi Hresize").
    iIntros (s p) "(Ha & Hb & Hp & Ho) Htemps Hpick".
    indexed_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext.
    iEval (rewrite /ur_changed) in "Hpick". destruct (bool_decide (n = 0)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_ur_zero _ _ pv p n with "[$Ha $Hb $Hp $Ho] Htemps Hpick").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump.
      by iApply (wps_ur_positive _ _ pv p n with "[$Ha $Hb $Hp $Ho] Htemps Hpick").
  Qed.
End Resize.
