From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells UCS4Widen GCNewCode GCReference ReferenceTrace.

Local Open Scope string_scope.

Section Callback.
  Context `{!refinedcG Σ}.

  Lemma read_tracer_field tr rt name v :
    is_Some (index_of (sl_members struct__reftracer_runtime_state) name) ->
    ⊢ reads_ptr (pointer_word tr (tracer_address rt) ∗ tracer_field rt name v)
      (use{PtrOp} ((!{PtrOp} (Val tr)) at{struct__reftracer_runtime_state} name))%E v.
  Proof. intros Hname. iApply read_field; first done. iApply read_cursor. Qed.

  Lemma wps_tracer_call_at labels rt a tr d destroy blocks fn data p (Q : iProp Σ) (Φ : val -> iProp Σ) :
    trace_site_at labels rt a tr d destroy blocks ->
    pointer_word a p -∗ pointer_word tr (tracer_address rt) -∗ d ↦|void*| -∗
    tracer_state rt (Some (fn, data)) -∗
    (tracer_state rt (Some (fn, data)) -∗ WP tracer_call fn p destroy data {{ _, Q }}) -∗
    (pointer_word a p -∗ pointer_word tr (tracer_address rt) -∗ d ↦|void*| -∗ Q -∗
       WPs Goto (trace_loop labels) {{ blocks, Φ }}) -∗
    WPs Goto (trace_hook labels) {{ blocks, Φ }}.
  Proof.
    iIntros (Hsite) "Ha Htr Hd (#Hrt & Hfn & Hdata) Hcall Hnext".
    iApply wps_goto; first exact (trace_invoke_at labels _ _ _ _ _ _ Hsite). iNext. wps_bind.
    iApply (read_tracer_field _ _ "tracer_data" _ ltac:(by eexists) with "[$Htr $Hdata]").
    iIntros "[Htr Hdata]".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind. iApply wp_call_bind.
    iApply (read_tracer_field _ _ "tracer_func" _ ltac:(by eexists) with "[$Htr $Hfn]").
    iIntros "[Htr Hfn]". simpl. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_cast_int _ _ (i2v (bool_to_Z destroy) u32) (bool_to_Z destroy));
      [by destruct destroy|by destruct destroy|].
    iNext. iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    iApply (wp_wand with "(Hcall [$Hrt $Hfn $Hdata])"). iIntros (r) "HQ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply ("Hnext" with "Ha Htr [Hd] HQ"). by iApply (forget_pointer with "Hd").
  Qed.

  Lemma wps_tracer_call rt a tr d destroy blocks fn data p (Q : iProp Σ) (Φ : val -> iProp Σ) :
    trace_site rt a tr d destroy blocks ->
    pointer_word a p -∗ pointer_word tr (tracer_address rt) -∗ d ↦|void*| -∗
    tracer_state rt (Some (fn, data)) -∗
    (tracer_state rt (Some (fn, data)) -∗ WP tracer_call fn p destroy data {{ _, Q }}) -∗
    (pointer_word a p -∗ pointer_word tr (tracer_address rt) -∗ d ↦|void*| -∗ Q -∗
       WPs Goto "#1" {{ blocks, Φ }}) -∗
    WPs Goto "#4" {{ blocks, Φ }}.
  Proof. apply (wps_tracer_call_at reference_labels). Qed.
End Callback.
