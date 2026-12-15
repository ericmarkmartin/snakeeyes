From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Protocol Iteration IteratorObjects IteratorDispatch.
From SnakeEyes.Iris Require Import Send.
From SnakeEyes.CAPI Require Import Unary Binary Stack Protocol Iteration Reference ObjectCall Send.
From SnakeEyes.CPython Require Import BufferRequest SearchFrame TypeError GetIterCode GetIterFrame
  GetIterBranches.

Local Open Scope string_scope.

Definition missing_iterator_text k :=
  abstract_bytes
    (match k with
     | Synchronous => "'%.200s' object is not iterable"
     | Asynchronous => "'%.200s' object is not an async iterable"
     end).

Section Missing.
  Context `{!refinedcG Σ} {W O S E : Type}.
  Variable m : iteration_protocol W O S E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver cursor_ref : loc -> O -> iProp Σ.
  Variable e : getiter_symbols.
  Local Notation objects := (iterator_objects m).
  Local Notation caps := (features objects).
  Local Notation lookup := (iteration_slot m).
  Local Notation post k := (get_iter_post runtime receiver cursor_ref caps lookup (iterator_route m) k).

  Definition missing_iterator_report k : iProp Σ :=
    (□ ∀ p x w, ⌜iterator_choice m k x w = NotIterable⌝ -∗ receiver p x -∗ runtime w None -∗
      type_error_fields (gi_error e) (gi_missing e) (missing_iterator_text k) p
        (receiver p x ∗ ∃ reason after, ⌜iteration_failure m (MissingIterator k x) w reason after⌝ ∗
          runtime after (Some reason)))%I.

  Definition missing_iterator_entries k : iProp Σ :=
    (fntbl_entry (gi_diagnose e) (type_error_body (gi_error e)) ∗ missing_iterator_report k ∗
      match k with
      | Synchronous => check_spec caps runtime receiver CheckSequence (gi_seqcheck e) ∗
          seq_iter_spec runtime receiver cursor_ref objects (gi_new e)
      | Asynchronous => emp
      end)%I.

  Lemma wps_gi_missing k f p x w :
    has_layout_loc (gi_obj f) void* -> iterator_choice m k x w = NotIterable ->
    fntbl_entry (te_type (gi_error e)) impl_Py_TYPE -∗
    fntbl_entry (gi_diagnose e) (type_error_body (gi_error e)) -∗ missing_iterator_report k -∗
    receiver p x -∗ runtime w None -∗ gi_ready f p None -∗
    WPs Goto (gi_label k "#2" "#8") {{gi_blocks e k f, gi_post f (post k p x w)}}.
  Proof.
    iIntros (Ha Hroute) "#Htype #Herror #Hreport Hp Hw (Ha & Ht & Hslot & Hr & Htmp)".
    iApply (wps_goto _ _ _ (Return (Call (Val (gi_diagnose e))
      [AddrOf (Val (gi_missing e)); (use{PtrOp} (Val (gi_obj f)))%E]))); first by destruct k.
    iNext. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl. rewrite /AddrOf. iApply @wp_value.
    iApply (wp_last_pointer _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof ("Hreport" with "[] Hp Hw") as "Hfields"; first done.
    iPoseProof (wp_type_error with "Herror Htype Hfields") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & Hp & Hfailure)".
    iDestruct "Hfailure" as (reason after Hreason) "Hw".
    iApply wps_return. iFrame "Ha Ht Hr Htmp Hp". iSplitL "Hslot"; first done.
    iExists (Raised reason), after. iSplit; last by iFrame.
    iPureIntro. apply (get_iterator_exact m k x w (Raised reason) after). rewrite Hroute. by exists reason.
  Qed.

  Lemma wps_gi_sequence f p x w :
    has_layout_loc (gi_obj f) void* ->
    lookup Synchronous w x = None -> supports CheckSequence (caps w x) = true ->
    seq_iter_spec runtime receiver cursor_ref objects (gi_new e) -∗
    receiver p x -∗ runtime w None -∗ gi_ready f p None -∗
    WPs Goto "#3" {{gi_blocks e Synchronous f, gi_post f (post Synchronous p x w)}}.
  Proof.
    iIntros (Ha Hnone Hseq) "Hnew Hp Hw (Ha & Ht & Hslot & Hr & Htmp)".
    iEval (rewrite /seq_iter_spec /generic_seq_iter -object_call_equiv) in "Hnew".
    iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "(Hnew Hp Hw)"). iIntros (v) "[Hp Hresult]".
    iDestruct "Hresult" as (out after Hcreate) "Hnew".
    iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iFrame "Ha Ht Hr Htmp Hp". iSplitL "Hslot"; first done.
    iExists out, after. iFrame "Hnew". iPureIntro.
    by apply (fallback_sequence m x w out after Hnone Hseq).
  Qed.

  Lemma wps_gi_no_slot k f p x w :
    has_layout_loc (gi_obj f) void* -> lookup k w x = None ->
    fntbl_entry (te_type (gi_error e)) impl_Py_TYPE -∗ missing_iterator_entries k -∗
    receiver p x -∗ runtime w None -∗ gi_ready f p None -∗
    WPs Goto (gi_label k "#1" "#8") {{gi_blocks e k f, gi_post f (post k p x w)}}.
  Proof.
    iIntros (Ha Hnone) "#Htype (#Herror & #Hreport & Hfallback) Hp Hw Hready".
    destruct k.
    - iDestruct "Hfallback" as "[#Hcheck Hnew]".
      iDestruct "Hready" as "[Ha Hlocals]".
      iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_wand with "(Hcheck Hp Hw)"). iIntros (v) "(%Hv & Hp & Hw)".
      iApply (wps_if _ _ _ _ _ _ _ _ Hv).
      destruct (supports CheckSequence (caps w x)) eqn:Hseq.
      + by iApply (wps_gi_sequence with "Hnew Hp Hw [$Ha $Hlocals]").
      + iApply (wps_goto _ _ _ (Goto "#2")); first done. iNext.
        iApply (wps_gi_missing Synchronous _ _ _ _ Ha with "Htype Herror Hreport Hp Hw [$Ha $Hlocals]").
        by rewrite /iterator_choice Hnone /iter_dispatch Hseq.
    - iApply (wps_gi_missing Asynchronous _ _ _ _ Ha with "Htype Herror Hreport Hp Hw Hready").
      by rewrite /iterator_choice Hnone.
  Qed.
End Missing.
