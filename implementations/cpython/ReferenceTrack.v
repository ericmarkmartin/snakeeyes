From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells TruthOps GCNewCode GCReference
  ReferenceTrace ReferenceTraceCall.

Local Open Scope string_scope.

Definition tracer_pointer (hook : option (addr * loc)) :=
  match hook with None => NULL_loc | Some (fn, _) => fn_loc fn end.

Section Track.
  Context `{!refinedcG Σ}.

  Lemma open_tracer rt hook :
    tracer_state rt hook -∗ loc_in_bounds rt (ly_size struct_runtime) ∗
    tracer_field rt "tracer_func" (tracer_pointer hook) ∗
    (tracer_field rt "tracer_func" (tracer_pointer hook) -∗ tracer_state rt hook).
  Proof.
    destruct hook as [[fn data]|]; rewrite /tracer_state /tracer_pointer.
    - iIntros "(#Hb & Hfn & Hdata)". iSplitR; first done. iSplitL "Hfn"; first done.
      iIntros "Hfn". by iFrame "Hb Hfn Hdata".
    - iIntros "[#Hb Hfn]". iSplitR; first done. iSplitL "Hfn"; first done.
      iIntros "Hfn". by iFrame "Hb Hfn".
  Qed.

  Lemma wps_tracer_end_at labels rt a tr d destroy blocks (Φ : val -> iProp Σ) :
    trace_site_at labels rt a tr d destroy blocks ->
    WPs Goto (trace_after labels) {{ blocks, Φ }} -∗ WPs Goto (trace_loop labels) {{ blocks, Φ }}.
  Proof.
    iIntros (Hsite) "Hnext".
    iApply wps_goto; first exact (trace_exit_at labels _ _ _ _ _ _ Hsite).
    iNext. by iApply (wps_if _ _ _ _ _ _ _ 0).
  Qed.

  Lemma wps_tracer_end rt a tr d destroy blocks (Φ : val -> iProp Σ) :
    trace_site rt a tr d destroy blocks ->
    WPs Goto "#3" {{ blocks, Φ }} -∗ WPs Goto "#1" {{ blocks, Φ }}.
  Proof. apply (wps_tracer_end_at reference_labels). Qed.

  Theorem wps_reftracer_track_at labels rt a tr d destroy blocks hook p (Q : iProp Σ) (Φ : val -> iProp Σ) :
    trace_site_at labels rt a tr d destroy blocks ->
    pointer_word a p -∗ tr ↦|void*| -∗ d ↦|void*| -∗ tracer_state rt hook -∗
    (tracer_state rt hook -∗ tracer_visit hook p destroy Q) -∗
    (pointer_word a p -∗ tr ↦|void*| -∗ d ↦|void*| -∗ Q -∗
        WPs Goto (trace_after labels) {{ blocks, Φ }}) -∗
    WPs Goto (trace_begin labels) {{ blocks, Φ }}.
  Proof.
    iIntros (Hsite) "Ha Htr Hd Hstate Hcall Hnext".
    iDestruct (open_tracer with "Hstate") as "(#Hrt & Hfn & Hstate)".
    iApply wps_goto; first exact (trace_enter_at labels _ _ _ _ _ _ Hsite). iNext. wps_bind.
    iApply (wp_get_member _ (val_of_loc rt) rt struct_runtime "ref_tracer" ⊤ with "Hrt");
      [apply val_to_of_loc|by eexists|]. iNext. fold (tracer_address rt).
    iApply (wps_store _ _ _ PtrOp with "Htr"); first apply val_of_loc_n_length.
    iIntros (Htr) "Htr". wps_bind. iApply wp_left_operand.
    iApply (read_tracer_field tr rt "tracer_func" (tracer_pointer hook)
      ltac:(by eexists) with "[$Htr $Hfn]"); first done.
    iIntros "[Htr Hfn]". iPoseProof ("Hstate" with "Hfn") as "Hstate".
    destruct hook as [[fn data]|].
    - iApply (wp_not_null with "[]"); first by rewrite /wp_if_precond /tracer_pointer /fn_loc.
      rewrite bool_decide_true; last discriminate.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_tracer_call_at labels _ _ _ _ _ _ _ _ _ _ _ Hsite with "Ha Htr Hd Hstate Hcall").
      iIntros "Ha Htr Hd HQ".
      iApply (wps_tracer_end_at labels _ _ _ _ _ _ _ Hsite).
      iPoseProof (forget_word with "Htr") as "Htr". by iApply ("Hnext" with "Ha Htr Hd HQ").
    - iApply (wp_not_null with "[]"); first iApply wp_if_precond_null.
      rewrite bool_decide_false; last by intros Hne; apply Hne.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply wps_goto; first exact (trace_skip_at labels _ _ _ _ _ _ Hsite). iNext.
      iApply (wps_tracer_end_at labels _ _ _ _ _ _ _ Hsite).
      iPoseProof (forget_word with "Htr") as "Htr". by iApply ("Hnext" with "Ha Htr Hd (Hcall Hstate)").
  Qed.

  Theorem wps_reftracer_track rt a tr d destroy blocks hook p (Q : iProp Σ) (Φ : val -> iProp Σ) :
    trace_site rt a tr d destroy blocks ->
    pointer_word a p -∗ tr ↦|void*| -∗ d ↦|void*| -∗ tracer_state rt hook -∗
    (tracer_state rt hook -∗ tracer_visit hook p destroy Q) -∗
    (pointer_word a p -∗ tr ↦|void*| -∗ d ↦|void*| -∗ Q -∗
        WPs Goto "#3" {{ blocks, Φ }}) -∗
    WPs Goto "#2" {{ blocks, Φ }}.
  Proof. apply (wps_reftracer_track_at reference_labels). Qed.
End Track.
