From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.

(* Common stack protocol for temporary object clients returning either
   an int status or a Py_ssize_t measurement. *)
Section Temporary.
  Context `{!refinedcG Σ}.
  Variable it : int_type.
  Variable call : loc -> expr.
  Variable drop : loc.
  Variable Φ : val -> iProp Σ.

  Definition saved_result h r :=
    (⌜∃ n, val_to_Z r it = Some n⌝ ∗ WP call_ptr drop h {{ _, Φ r }})%I.
  Definition integer_steps z : iProp Σ :=
    (∃ h, ⌜val_to_loc z = Some h⌝ ∗ wp_if_precond h ∗
      ((⌜h = NULL_loc⌝ ∗ Φ (i2v (-1) it)) ∨
       (⌜h.2 <> 0⌝ ∗ WP call h {{ saved_result h }})))%I.

  Lemma wps_choose_temporary Q Ψ c z yes no join :
    c ↦|void*| -∗ integer_steps z -∗
    ((c ↦|void*| -∗ Φ (i2v (-1) it) -∗ WPs no {{ Q, Ψ }}) ∧
     (∀ h, ⌜has_layout_loc c void*⌝ -∗ c ↦ val_of_loc h -∗
       WP call h {{ saved_result h }} -∗ WPs yes {{ Q, Ψ }})) -∗
    WPs (Val c <-{PtrOp} Val z;
      if{PtrOp,join}: use{PtrOp} (Val c) then yes else no) {{ Q, Ψ }}.
  Proof.
    iIntros "Hc H Hk". iDestruct "H" as (h Hz) "[Htest H]".
    have Hwidth : has_layout_val z void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id z PtrOp by intros st; rewrite /mem_cast /= Hz.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
    wps_bind. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|exact Hc|exact Hwidth|].
    iNext. iIntros (st) "Hc". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
    iDestruct "H" as "[[-> Hnull]|[%Hnz Hcall]]".
    - rewrite bool_decide_false; last by intros H; apply H.
      iDestruct "Hk" as "[Hk _]". iApply ("Hk" with "[Hc] Hnull"). by iExists z; iFrame.
    - rewrite bool_decide_true; last by intros ->.
      destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
      iDestruct "Hk" as "[_ Hk]". by iApply ("Hk" with "[//] Hc Hcall").
  Qed.

  Lemma wps_save_release Q Ψ c v h r :
    has_layout_loc c void* ->
    c ↦ val_of_loc h -∗ v ↦|it_layout it| -∗ saved_result h r -∗
    (c ↦|void*| -∗ v ↦|it_layout it| -∗ Φ r -∗ Ψ r) -∗
    WPs (Val v <-{IntOp it} Val r;
      expr: (Call (drop) [@{expr} use{PtrOp} (Val c)]);
      Return (use{IntOp it} (Val v))) {{ Q, Ψ }}.
  Proof.
    iIntros (Hc) "Hc Hv [%Hr Hdrop] Hk". destruct Hr as [n Hr].
    iApply (wps_store _ _ _ (IntOp it) with "Hv"); first exact (val_to_Z_length _ _ _ Hr).
    iIntros (Hv) "Hv".
    wps_bind. iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
    iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
    iApply (wp_wand with "Hdrop"). iIntros (ignored) "Hpost".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    wps_bind. iApply (wp_int_local _ _ _ _ _ Hv Hr with "Hv"). iIntros "Hv".
    iApply wps_return. iApply ("Hk" with "Hc [Hv] Hpost").
    by iApply (forget_int _ _ _ _ Hv Hr with "Hv").
  Qed.
End Temporary.
