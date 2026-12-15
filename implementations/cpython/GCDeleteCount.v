From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields GCMalloc GCInterpreter GCLinkFields
  GCLinkControls GCControlState GCDeleteCode GCDeleteFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition after_delete n := if bool_decide (n > 0) then n - 1 else n.

Lemma link_delete_count n : 0 ≤ n -> after_delete (n + 1) = n.
Proof. intros. rewrite /after_delete bool_decide_true; lia. Qed.

Local Ltac delete_jump :=
  iApply wps_goto; [by rewrite /delete_blocks lookup_fmap /=|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Count.
  Context `{!refinedcG Σ}.

  Definition allocation_count interp n :=
    signed_cell (young_field (interpreter_gc interp) "count") n.

  (* This is a guarded decrement of a signed int. The no-op branch
     covers all nonpositive values, including the minimum signed int. *)
  Lemma wps_delete_count e d f t interp n Φ :
    state_entries e -∗ gc_context e t interp -∗ allocation_count interp n -∗
    state_slot f ↦|void*| -∗
    (state_slot f ↦|void*| -∗ gc_context e t interp -∗
      allocation_count interp (after_delete n) -∗ WPs Goto "#2" {{ delete_blocks e d f, Φ }}) -∗
    WPs Goto "#1" {{ delete_blocks e d f, Φ }}.
  Proof.
    iIntros "Hstate Hctx Hcount Hs Hnext". delete_jump.
    iApply (wps_prepare_state with "Hstate Hctx Hs"). iIntros (Hs) "Hs _ Hctx".
    iAssert (loc_in_bounds interp (ly_size struct__is)) as "#Hinterp"; first by iDestruct "Hctx" as "[$ _]".
    iPoseProof (control_bounds with "Hinterp") as "#Hb".
    iPoseProof (read_young_field _ _ "count" Hs ltac:(by eexists) with "Hb") as "#Hread".
    wps_bind. iApply wp_left_operand.
    iApply (wp_signed_cell with "Hread Hs Hcount"). iIntros (v Hv) "Hs Hcount".
    iApply (wp_int_gt _ _ _ n 0); [done|done|]. iNext. rewrite /after_delete.
    destruct (bool_decide (n > 0)) eqn:Hgt.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. delete_jump.
      apply bool_decide_eq_true in Hgt.
      have Hn := val_to_Z_in_range _ _ _ Hv.
      have Hdec : (n - 1) ∈ i32.
      { change (-(2^31) ≤ n ≤ 2^31 - 1) in Hn. change (-(2^31) ≤ n - 1 ≤ 2^31 - 1). lia. }
      wps_bind. iApply wp_left_operand.
      iApply (wp_signed_cell with "Hread Hs Hcount"). iIntros (u Hu) "Hs Hcount".
      iApply (wp_int_arithop _ _ _ _ n 1 (n - 1)); [done|done|done|done|].
      iIntros (r Hr). iNext.
      iApply (wps_signed_cell _ _ _ _ _ _ _ _ _ (val_to_of_Z _ _ _ _ Hr)
        with "Hread Hs Hcount"). iIntros "Hs Hcount".
      iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
      by iApply ("Hnext" with "Hs Hctx Hcount").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. delete_jump.
      iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
      by iApply ("Hnext" with "Hs Hctx Hcount").
  Qed.
End Count.
