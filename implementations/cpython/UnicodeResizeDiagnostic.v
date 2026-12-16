From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ReserveCells SizeDispatch SequenceCheck DiagnosticInternal
  UnicodeAppendGuard UnicodeResizeGuard UnicodeResizeEntry UnicodeResizeValid.
Require SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Errors.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable step : W -> E -> W -> Prop.
  Implicit Types (P : iProp Σ).

  Definition ur_diagnostic e d line :=
    (diagnostic_entries d (ur_bad e) ∗ diagnostic_access runtime d ∗
      diagnostic_install runtime d (ur_file e) line step)%I.

  Definition ur_rejection w P v :=
    (⌜val_to_Z v i32 = Some (-1)⌝ ∗ P ∗
      ∃ err after, ⌜step w err after⌝ ∗ runtime after (Some err))%I.

  Lemma ur_report e d line w P :
    val_to_Z (i2v line i32) i32 = Some line ->
    ur_diagnostic e d line -∗ runtime w None -∗ P -∗
    WP ur_bad_call e line {{ _, ur_rejection w P (i2v (-1) i32) }}.
  Proof.
    iIntros (Hline) "(Hfn & Haccess & Hinstall) Hw HP".
    iPoseProof (wp_internal_report _ _ _ _ _ _ _ Hline
      with "Hfn Haccess Hinstall Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hout". by iFrame.
  Qed.

  Theorem wp_client_resize_no_slot client api e d nv n w :
    val_to_Z nv i64 = Some n ->
    fntbl_entry client (Code.impl_client_resize api) -∗ fntbl_entry api (ur_body e) -∗
    ur_diagnostic e d 1907 -∗ runtime w None -∗
    WP call_index client NULL_loc nv {{ ur_rejection w emp }}.
  Proof.
    iIntros (Hv) "Hclient Hfn Hdiag Hw".
    iApply (wp_forward_index _ _ _ _ _ _ Hv with "Hclient").
    iApply (wp_PyUnicode_Resize _ _ _ _ _ _ Hv with "Hfn").
    rewrite /ur_request bool_decide_eq_true_2; last done.
    by iApply (ur_report with "Hdiag Hw []").
  Qed.

  Theorem wp_client_resize_null client api e d pv nv n w :
    val_to_Z nv i64 = Some n ->
    fntbl_entry client (Code.impl_client_resize api) -∗ fntbl_entry api (ur_body e) -∗
    ur_diagnostic e d 1913 -∗ pointer_word pv NULL_loc -∗ runtime w None -∗
    WP call_index client pv nv {{ ur_rejection w (pointer_word pv NULL_loc) }}.
  Proof.
    iIntros (Hv) "Hclient Hfn Hdiag Hslot Hw".
    iApply (wp_forward_index _ _ _ _ _ _ Hv with "Hclient").
    iApply (wp_PyUnicode_Resize _ _ _ _ _ _ Hv with "Hfn").
    iAssert (loc_in_bounds pv 0) as "#Hlive".
    { iDestruct "Hslot" as "[_ Hslot]". by iApply heap_mapsto_loc_in_bounds_0. }
    iDestruct (loc_in_bounds_has_alloc_id with "Hlive") as %[x Hx].
    rewrite /ur_request bool_decide_false; last by intros ->.
    iExists NULL_loc, emp%I, false. iFrame "Hslot". iSplitR.
    { rewrite /ur_checked /ua_testable bool_decide_eq_true_2; last done.
      iSplit; first done. by iIntros "!> %Hbad". }
    iSplitR; first done. iIntros "Hslot _".
    rewrite /ur_rejected bool_decide_eq_true_2; last done.
    by iApply (ur_report with "Hdiag Hw Hslot").
  Qed.

  Theorem wp_client_resize_bad client api e d pv p nv n t flags w :
    val_to_Z nv i64 = Some n -> feature flags (1 ≪ 28) = false ∨ n < 0 ->
    fntbl_entry client (Code.impl_client_resize api) -∗ ur_code api e -∗
    ur_diagnostic e d 1913 -∗ pointer_word pv p -∗ object_type p t -∗
    type_flags t flags -∗ runtime w None -∗
    WP call_index client pv nv {{ ur_rejection w
      (pointer_word pv p ∗ object_type p t ∗ type_flags t flags) }}.
  Proof.
    iIntros (Hv Hbad) "Hclient Hcode Hdiag Hslot Hp Hflags Hw".
    iApply (wp_client_resize_checked _ _ _ _ _ _ _ _ _ _ Hv with
      "Hclient Hcode Hslot Hp Hflags"). iIntros "Hslot Hp Hflags".
    have Hreject : negb (feature flags (1 ≪ 28)) || bool_decide (n < 0) = true.
    { destruct Hbad as [->|Hbad]; first done. by rewrite bool_decide_eq_true_2 // orb_true_r. }
    rewrite Hreject. by iApply (ur_report _ _ _ _
      (pointer_word pv p ∗ object_type p t ∗ type_flags t flags)%I with "Hdiag Hw [$Hslot $Hp $Hflags]").
  Qed.
End Errors.
