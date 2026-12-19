From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe SequenceCheck GCLinks GCType GCPreHeader
  GCObserveBits GCParticipation FinalizerCode FinalizerMark FinalizerGate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition finalize_blocks e a b := local_blocks (finalize_body e) "self" "tp" a b.

Ltac finalize_jump :=
  iApply wps_goto; [rewrite /finalize_blocks /local_blocks lookup_fmap; done|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Tail.
  Context `{!refinedcG Σ}.

  Definition finalize_slot t target :=
    ptr_field t struct__typeobject "tp_finalize" (pointer target).

  Lemma wps_finalize_done a b p t blocks (Q : iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc t -∗ Q -∗
    WPs Return VOID {{ blocks, local_post a b (λ _, Q) }}.
  Proof.
    iIntros (Ha Hb) "Ha Hb HQ". iApply wps_return. iFrame "HQ".
    iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.

  Lemma wps_finalize_invoke e a b p t fn (Q : iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    fntbl_entry (fz_gc e) GCNewCode.impl__PyType_HasFeature -∗
    fntbl_entry (fz_head e) impl__Py_AS_GC -∗
    fntbl_entry (fz_mark e) (impl__PyGC_SET_FINALIZED (fz_head e)) -∗
    a ↦ val_of_loc p -∗ b ↦ val_of_loc t -∗ finalize_slot t (Some fn) -∗
    (finalize_slot t (Some fn) -∗ WP call_ptr (fn_loc fn) p {{ _, finalizer_return p t Q }}) -∗
    WPs Goto "#2" {{ finalize_blocks e a b, local_post a b (λ _, Q) }}.
  Proof.
    iIntros (Ha Hb) "Htest Hhead Hmark Ha Hb Hslot Hcall".
    finalize_jump. wps_bind. iApply wp_call_bind.
    iPoseProof (read_local b t Hb) as "#Htype".
    iPoseProof (read_field _ _ _ struct__typeobject "tp_finalize" (fn_loc fn)
      ltac:(by eexists) with "Htype") as "#Hload".
    iApply ("Hload" with "[$Hb $Hslot]"). iIntros "[Hb Hslot]". simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hcall Hslot)"). iIntros (r) "Hafter".
    iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
    iDestruct "Hafter" as (flags k) "[Hflags Hnext]".
    rewrite /finalizer_flags /have_gc. iDestruct "Hflags" as "[Hflags Hlink]".
    wps_bind. iApply (wp_gc_test _ _ _ _ _ 16384 _ Hb with "Htest Hb Hflags []");
      first iApply wp_gc_mask.
    iIntros (v Hv) "Hb Hflags".
    iApply wps_if; first exact Hv. destruct (feature flags 16384).
    - finalize_jump. wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iPoseProof (wp__PyGC_SET_FINALIZED with "Hmark Hhead Hlink") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (ret) "Hlink".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      iApply (wps_finalize_done with "Ha Hb"); [done|done|].
      by iApply ("Hnext" with "[$Hflags $Hlink]").
    - finalize_jump. iApply (wps_finalize_done with "Ha Hb"); [done|done|].
      by iApply ("Hnext" with "[$Hflags]").
  Qed.
End Tail.
