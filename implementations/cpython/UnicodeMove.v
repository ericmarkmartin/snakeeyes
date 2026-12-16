From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell Probe ReferenceTrace
  UnicodeClass UnicodeAppendWidths UnicodeResizeGuard UnicodeMoveFrame UnicodeMoveMeasure
  UnicodeMoveGuard UnicodeMoveCache UnicodeMoveTrace UnicodeMoveRequest UnicodeMoveRestore
  UnicodeMoveFallback.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Compact.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition um_reallocate e p n c Φ :=
    um_request e p (allocation_size c n)
      (um_initialize e p (um_nomemory e (Φ (val_of_loc NULL_loc))))
      (λ r, um_initialize e r (um_record e r c n (Φ (val_of_loc r)))).

  Definition um_notify e p n c Φ :=
    (∃ hook, tracer_state (um_runtime e) hook ∗
      (tracer_state (um_runtime e) hook -∗
        tracer_visit hook p true (um_reallocate e p n c Φ)))%I.

  Definition um_attempt e p n c Φ :=
    if bool_decide (n > allocation_limit c) then um_nomemory e (Φ (val_of_loc NULL_loc))
    else um_purge e p (um_notify e p n c Φ).

  Definition um_mutate e p n Φ :=
    (∃ c P, um_observe e p c P ∗ P ∗ (P -∗ um_attempt e p n c Φ))%I.

  Definition um_resize_compact e p n Φ :=
    (∃ P edit, reads_flag P (call_ptr (ur_modifiable (um_resize e)) p) edit ∗ P ∗
      (P -∗ if edit then um_mutate e p n Φ else um_fallback e p n Φ))%I.

  Lemma wps_um_mutate e s p n Φ :
    0 < n -> um_saved s p n -∗ um_mutate e p n Φ -∗
    WPs Goto "#1" {{ um_blocks e s, um_post s Φ }}.
  Proof.
    iIntros (Hn) "Hs (%c & %P & Hmeasure & HP & Htry)".
    iApply (wps_um_measure with "Hmeasure Hs HP"). iIntros "Hargs Hptrs Hb Hsizes HP".
    iSpecialize ("Htry" with "HP"). iEval (rewrite /um_attempt) in "Htry".
    iApply (wps_um_limit _ _ _ _ c with "[$Hargs $Hptrs $Hb $Hsizes]"). iSplit.
    - iIntros (Hover). by rewrite bool_decide_true.
    - iIntros (Hfit) "Hs". rewrite bool_decide_false; last lia.
      iApply (wps_um_purge _ _ _ _ _ _ _ Hn Hfit with "Hs Htry").
      iIntros "Hs (%hook & Hstate & Hvisit)".
      iApply (wps_um_trace with "Hs Hstate Hvisit"). iIntros "Hs Hrequest".
      have Hsize := proj2 (proj2 (proj2 (allocation_fits c n Hn Hfit))).
      iApply (wps_um_request _ _ _ _ _ _ _ _ Hsize with "Hs Hrequest"). iSplit.
      + iIntros "Hs Hfail". by iApply (wps_um_failed with "Hs Hfail").
      + iIntros (r Hnz) "Ha Hsz Ht Hd Hc Hr Hrestore".
        by iApply (wps_um_restored with "Ha Hsz Ht Hd Hc Hr Hrestore").
  Qed.

  Theorem wp_resize_compact api e p v n Φ :
    val_to_Z v i64 = Some n -> 0 < n ->
    fntbl_entry api (um_body e) -∗ um_resize_compact e p n Φ -∗
    WP call_index api p v {{ Φ }}.
  Proof.
    iIntros (Hv Hn) "Hfn (%P & %edit & #Hread & HP & Hnext)".
    iApply (wp_um_frame _ _ _ _ _ _ Hv with "Hfn"). iIntros (s) "([Hp Hn] & Htail)".
    iPoseProof (ua_local _ (um_p s) p P i32 (bool_to_Z edit) with "Hread") as "#Hlocal".
    indexed_jump. wps_bind. iApply wp_right_operand.
    iApply ("Hlocal" with "[$Hp $HP]"). iIntros (z Hz) "[Hp HP]".
    iApply (wp_int_eq _ _ _ 0 (bool_to_Z edit)); [done|done|]. iNext.
    iSpecialize ("Hnext" with "HP"). destruct edit.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump.
      by iApply (wps_um_mutate _ _ _ _ _ Hn with "[$Hp $Hn $Htail] Hnext").
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply (wps_um_copy with "[$Hp $Hn $Htail] Hnext").
  Qed.
End Compact.
