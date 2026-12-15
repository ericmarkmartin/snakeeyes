From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Errors.
From SnakeEyes.CAPI Require Import Unary Binary Errors.
From SnakeEyes.CPython Require Import Fields TypeChecks ExceptionCode Thread Indicator.

Local Open Scope string_scope.

Section Matching.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable exception_type : W -> E -> loc.

  (* This wrapper always tests the class read from current_exception.
     Its continuation can require less than general exception matching,
     e.g. the single StopIteration class in PyIter_Next. *)
  Lemma wp__PyErr_ExceptionMatches helper given current t q w e (Φ : val -> iProp Σ) :
    fntbl_entry helper (impl__PyErr_ExceptionMatches given current) -∗
    indicator_get runtime exception_type current t -∗ runtime w (Some e) -∗
    (runtime w (Some e) -∗ WP call_pair given (exception_type w e) q {{ Φ }}) -∗
    WP call_pair helper t q {{ Φ }}.
  Proof.
    iIntros "Hfn #Hget Hw Hcall".
    iApply (wp_type_pair_named "tstate" "exc" with "Hfn"); try done.
    iIntros (a b Ha Hb) "Ha Hb".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof ("Hget" $! w (Some e)) as "#Hcurrent".
    iApply ("Hcurrent" with "Hw"). iIntros "Hw".
    iApply (read_local _ _ Hb with "Hb"). iIntros "Hb".
    iApply (wp_wand with "(Hcall Hw)"). iIntros (r) "HΦ". iApply wps_return.
    iFrame "HΦ". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Hb").
  Qed.

  Variable receiver : loc -> O -> iProp Σ.
  Variable view : exception_view W O E.

  (* To use the existing two-object contract, expose a borrowed receiver
     for the class of the normalized exception currently held by the thread. *)
  Definition pending_class : iProp Σ :=
    (□ ∀ w e, runtime w (Some e) -∗ ⌜class_valid view w (class_of view w e)⌝ ∗
      receiver (exception_type w e) (class_of view w e) ∗ runtime w (Some e))%I.

  Lemma wp_PyErr_ExceptionMatches api helper get given current t :
    fntbl_entry api (impl_PyErr_ExceptionMatches helper get) -∗
    fntbl_entry helper (impl__PyErr_ExceptionMatches given current) -∗
    thread_get runtime get t -∗ indicator_get runtime exception_type current t -∗
    pending_class -∗ given_matches_spec runtime receiver view given -∗
    matches_spec runtime receiver view api.
  Proof.
    iIntros "#Hfn #Hhelper #Hget #Hcurrent #Hclass #Hgiven !>" (q target classes w e Htarget)
      "Hq Hw".
    iApply (wp_one_local "exc" "tstate" with "Hfn"); try done.
    iIntros (a tmp Ha) "Ha Htmp".
    iApply wps_goto; [by rewrite /local_blocks lookup_fmap /=|iNext].
    rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_get_thread with "Hget Hw Htmp"). iIntros (Htmp) "Htmp Hw".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_local _ _ Htmp with "Htmp"). iIntros "Htmp".
    iApply (read_local _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp__PyErr_ExceptionMatches with "Hhelper Hcurrent Hw"). iIntros "Hw".
    iDestruct ("Hclass" with "Hw") as "(%Hvalid & Hp & Hw)".
    iPoseProof ("Hgiven" $! _ _ _ (class_of view w e) _ classes w (Some e)
      with "[] [] Hp Hq Hw") as "Hcall"; [by iPureIntro; constructor|done|].
    iApply (wp_wand with "Hcall"). iIntros (r) "[_ Hresult]". iApply wps_return.
    iFrame "Hresult". iSplitL "Ha"; first by iApply (forget_pointer with "Ha").
    by iApply (forget_pointer with "Htmp").
  Qed.
End Matching.
