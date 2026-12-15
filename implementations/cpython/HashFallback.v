From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Number HashInteger.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Fields HashSlotCode HashSlotFrame HashRemap.

Local Open Scope string_scope.

Lemma hash_already_reserved (h : hash_value (max_int ssize_t)) :
  reserve_error (hash_Z h) = hash_Z h.
Proof. by rewrite /reserve_error (proj2 (Z.eqb_neq _ _) (hash_valid _ h)). Qed.

Section Fallback.
  Context `{!refinedcG Σ}.

  Definition integer_hash_word env target :=
    ptr_field (hs_integer env) struct__typeobject "tp_hash" (fn_loc target).

  (* This load is from the static PyLong_Type, even when the method
     returned an integer subclass with another tp_hash. *)
  Definition fallback_call env r n (P : iProp Σ) :=
    (∃ target, integer_hash_word env target ∗
       (integer_hash_word env target -∗
        WP call_ptr (fn_loc target) r {{ v, ⌜val_to_Z v ssize_t = Some n⌝ ∗ P }}))%I.

  Definition overflow_cleanup env r (Φ : val -> iProp Σ) :=
    (WP Call (Val (hs_clear env)) [] {{ _,
       ∃ h : hash_value (max_int ssize_t), fallback_call env r (hash_Z h)
         (hash_cleanup (hs_decref env) r (hash_Z h) Φ) }})%I.

  Lemma wps_hash_fallback env f r Φ :
    has_layout_loc (hs_result f) void* ->
    slot_idle f -∗ hs_result f ↦ val_of_loc r -∗ hs_value f ↦|it_layout ssize_t| -∗
    overflow_cleanup env r Φ -∗
    WPs Goto "#9" {{ slot_blocks env f, slot_post f Φ }}.
  Proof.
    iIntros (Hr) "Hidle Hr Hh Hclear". hash_slot_jump. wps_bind.
    iApply (wp_wand with "Hclear"). iIntros (v) "H".
    iDestruct "H" as (h target) "[Hfield Hcall]".
    iApply wps_exprs. iApply step_fupd_intro; first done. iModIntro.
    wps_bind. iApply wp_call_bind.
    iAssert (reads_ptr emp (Val (hs_integer env)) (hs_integer env)) as "#Htype".
    { iIntros "!>" (Ψ) "_ Hnext". iApply @wp_value. by iApply "Hnext". }
    iPoseProof (read_field _ _ _ struct__typeobject "tp_hash" (fn_loc target)
      ltac:(by eexists) with "Htype") as "#Hread".
    iApply ("Hread" with "[$Hfield]"). iIntros "[_ Hfield]".
    iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr".
    iApply (wp_wand with "(Hcall Hfield)"). iIntros (u) "[%Hu Hdrop]".
    iApply (wps_store _ _ _ (IntOp ssize_t) with "Hh"); first exact (val_to_Z_length _ _ _ Hu).
    iIntros (Hh) "Hh".
    iApply (wps_remap_hash _ _ _ _ _ _ Hr Hh Hu with "Hidle Hr Hh").
    by rewrite hash_already_reserved.
  Qed.
End Fallback.
