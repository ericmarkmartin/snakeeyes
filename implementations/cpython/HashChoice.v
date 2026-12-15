From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Methods MethodProbe Number HashInteger MethodHash.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import TruthDispatch TypeChecks MethodDispatch HashCode
  HashFailure HashDispatch HashApi HashSlotFrame HashInvoke HashNone.

Local Open Scope string_scope.

Section Choice.
  Context `{!refinedcG Σ} {W A S E : Type} `{Countable Id}.
  Variable profile : hash_profile W Id A S E (max_int ssize_t).
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> Id -> iProp Σ.
  Variable target_owned : loc -> method_target Id -> iProp Σ.
  Variable class : W -> E -> loc.
  Variable env : hash_symbols.

  Local Notation methods := (hash_methods profile).
  Local Notation missing := (hash_missing (hs_dispatch env)).
  Local Notation get_type := (hash_get_type (hs_dispatch env)).
  Local Notation result := (λ p x w, hash_action_post runtime receiver (python_hash profile x) p x w).
  Local Notation entries :=
    (hash_invoke_entries profile runtime receiver owned target_owned class env).

  Definition hash_diagnostics : iProp Σ :=
    (fntbl_entry missing (hash_failure_body (hs_diagnostic env) get_type) ∗
     fntbl_entry get_type impl_Py_TYPE ∗
     ∀ err, hash_format_call runtime receiver (λ x, unhashable profile x err)
        (hs_diagnostic env) err)%I.

  Definition hash_target_pointers : iProp Σ :=
    (loc_in_bounds (hs_none env) 0 ∗
      □ ∀ fn t w, valid_pointer (target_owned fn t ∗ runtime w None) fn ∗
        valid_pointer (target_owned fn t ∗ runtime w None) (hs_none env) ∗
        (target_owned fn t -∗ runtime w None -∗
          ⌜same_type fn (hs_none env) =
            bool_decide (method_function t = MethodHash.none_object profile)⌝))%I.

  Lemma wp_failed_hash_probe p x w mid err :
    (forall e after, unhashable profile x err mid e after ->
       probe_hash profile x w (Raised e) after) ->
    hash_diagnostics -∗ receiver p x -∗ runtime mid err -∗
    WP call_ptr missing p {{ result p x w }}.
  Proof.
    iIntros (Hlift) "(#Herror & #Htype & #Hformat) Hp Hw".
    iPoseProof ("Hformat" $! err) as "#Hreport".
    iPoseProof (wp_unhashable_at with "Herror Htype Hreport Hp Hw") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & $ & H)".
    iDestruct "H" as (e after He) "Hw". iExists (Raised e), after. iSplit; last by iFrame.
    iPureIntro. exists (Raised e), after. by split; [apply Hlift|].
  Qed.

  Lemma hash_invoke_continuation p x t w mid :
    lookup_step methods hash_name x w (Some (Returned t)) mid ->
    method_function t ≠ MethodHash.none_object profile ->
    ⊢ invoke_continuation profile runtime receiver p x t mid (result p x w).
  Proof.
    intros Hlookup Hnot.
    iIntros (v out after Hrun Hv) "Hp Hw". iFrame "Hp". iExists out, after.
    iSplit; last by destruct out; iFrame.
    iPureIntro. destruct Hrun as (first & final & Hcall & Hrest).
    exists first, final. split; last done. rewrite /probe_hash.
    eapply resume_lookup; first exact Hlookup.
    by rewrite /hash_target bool_decide_false.
  Qed.

  Theorem wps_hash_choice f p x w v :
    has_layout_loc (hs_self f) void* -> has_layout_loc (hs_func f) void* ->
    hash_target_pointers -∗ hash_diagnostics -∗ entries -∗
    method_lookup_post methods hash_name runtime receiver target_owned p x w (hs_unbound f) v -∗
    hs_self f ↦ val_of_loc p -∗ hs_func f ↦ v -∗ hs_old f ↦|void*| -∗ hs_dst f ↦|void*| -∗
    hs_result f ↦|void*| -∗ hs_value f ↦|it_layout ssize_t| -∗
    WPs after_lookup env f {{ slot_blocks env f, slot_post f (result p x w) }}.
  Proof.
    iIntros (Ha Hb) "[#Hnone #Hpointers] #Herror #Hentries Hlookup Ha Hb Ho Hd Hr Hh".
    iDestruct "Hlookup" as (out mid Hlookup) "(Hvalue & Hp & Hw)".
    destruct out as [[t|e]|].
    - iDestruct "Hvalue" as (fn -> Htarget Hu) "[Hu Htarget]".
      iDestruct ("Hpointers" $! fn t mid) as "(#Hfn & #Hglobal & Heq)".
      iAssert (⌜same_type fn (hs_none env) =
        bool_decide (method_function t = MethodHash.none_object profile)⌝)%I as %Heq.
      { by iApply ("Heq" with "Htarget Hw"). }
      iApply (wps_present_hash _ _ _ _ _ Hb with "Hfn Hglobal Hb [$Htarget $Hw]").
      iIntros "Hb [Htarget Hw]". rewrite Heq. case_bool_decide as Hnone.
      + iPoseProof "Hentries" as "(_ & _ & #Hdrop & _)".
        iPoseProof (forget_int _ _ _ _ Hu (i2v_bool_Some (method_unbound t) i32) with "Hu") as "Hu".
        iApply (wps_clear_hash_target _ _ _ _ _ Ha Hb
          with "Ha Hb [$Ho $Hu $Hd] Hr Hh").
        iApply (wp_wand with "(Hdrop Htarget Hw)"). iIntros (v) "H".
        iDestruct "H" as (after Hdrop) "Hw".
        iApply (wp_failed_hash_probe with "Herror Hp Hw").
        intros e last He. rewrite /probe_hash. eapply resume_lookup; first exact Hlookup.
        apply (none_target _ _ _ _ _ _ Hnone). exists after. split; first done. by exists e.
      + iApply (wps_slot_invoke with "Hentries Hp Htarget Hw Ha Hb Hu Ho Hd Hr Hh");
          [done|done|done|done|].
        by iApply hash_invoke_continuation.
    - iDestruct "Hvalue" as "[-> Hu]".
      iApply (wps_absent_hash _ _ _ _ Ha Hb with "Hnone Ha Hb [$Ho $Hu $Hd] Hr Hh").
      iApply (wp_failed_hash_probe with "Herror Hp Hw").
      intros reason last He. rewrite /probe_hash. eapply resume_lookup; first exact Hlookup.
      by exists reason.
    - iDestruct "Hvalue" as "[-> Hu]".
      iApply (wps_absent_hash _ _ _ _ Ha Hb with "Hnone Ha Hb [$Ho $Hu $Hd] Hr Hh").
      iApply (wp_failed_hash_probe with "Herror Hp Hw").
      intros reason last He. rewrite /probe_hash. eapply resume_lookup; first exact Hlookup.
      by exists reason.
  Qed.
End Choice.
