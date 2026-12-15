From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result ExceptionStack ContextManager
  ManagerProfile ManagerScript ManagerRun.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection Tracing RootList
  GraphRead GraphRoots GraphHandles GraphIndicator GraphReplies CountedGraph ExceptionStack
  ContextManager ContextFrames ContextScope ContextHooks ManagerMethods ManagerEdit
  ManagerCalls ManagerGraph ManagerSetup ManagerTrace ManagerCallTrace StorageRead.

Section Leave.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation model := (script_model policy script).
  Local Notation discard := (discard_temporary γ).
  Local Notation trace := (manager_trace policy script γ η ρ).
  Local Notation receipt := (with_return (@Some Id)).
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (s : handler_stack Id)
    (err : option Id) (x : Id).
  Local Notation extra := (script_extra policy script γ).
  Local Notation raw := (script_exit_call policy script γ ρ).
  Local Notation invoke := (exit_with_args (A := unit) model γ η ρ id extra raw).
  Local Notation call_exit := (managed_exit (A := unit) model γ η ρ id extra raw).
  Local Notation test := (script_test_call script γ ρ).
  Local Notation finish := (finish_context γ η ρ).
  Local Notation leave := (leave_binding discard call_exit test finish).
  Local Notation release := (trace_drop policy script γ η ρ).

  Lemma trace_exit_call s h rs f (r : api_result unit Id) :
    trace s h rs None -∗ run invoke (f,r) (λ out,
      ⌜invoke_exit model f (exit_args model h r) h out h⌝ ∗
      returned_ref (root γ) out ∗ trace s h (receipt rs out) (pending_error out))%I.
  Proof.
    iIntros "Hw".
    iApply (run_storage_read (exit_store γ η ρ id extra) (exit_input model)
      h (s,None,trace s h rs None) (f,r) (f,exit_args model h r) _ eq_refl with "[Hw]").
    { iFrame "Hw". iIntros "!> Hw". by iApply (trace_as_public with "Hw"). }
    iIntros "[Hw _]".
    iPoseProof (trace_object_callback policy script γ η ρ (exit_event policy script)
      s h rs (f,exit_args model h r) (exit_reserved script _ _) with "Hw") as "H".
    iApply (run_wand raw with "H"). iIntros (out) "(-> & Hr & Hw)". by iFrame.
  Qed.

  Lemma trace_verdict s h rs e x :
    root γ x -∗ trace s h (rs ⊎ {[+ x +]}) None -∗ run test (e,x) (λ out,
      ⌜test_exit_result model e x h out h⌝ ∗ trace s h rs (pending_error out))%I.
  Proof.
    iIntros "Hx Hw".
    iPoseProof (trace_scalar_callback policy script γ η ρ
      (λ a : Id * Id, truth_reply script a.1 a.2) s h _ (e,x)
      (truth_reserved script e x) with "Hw") as "H".
    iApply (run_wand (scalar_callback γ ρ _) with "H"). iIntros (out) "[-> Hw]".
    iApply (release s h rs _ x _ with "Hx Hw"). iIntros "Hw". by iFrame.
  Qed.

  Lemma trace_finish s h rs f e v :
    root γ f -∗ frame_ticket η s -∗
    trace (push_frame (Some e) s) h (rs ⊎ {[+ e +]} ⊎ {[+ f +]}) (pending_error v) -∗
    run finish (f,e,v) (λ _, trace s h rs (resolved e v)).
  Proof.
    iIntros "Hf Hticket Hw".
    iApply (release _ h _ _ f _ with "Hf Hw"). iIntros "Hw".
    by iApply (trace_restore_handler with "Hticket Hw").
  Qed.

  Lemma trace_leave s h rs f (r : api_result unit Id) :
    root γ f -∗ trace s h (rs ⊎ {[+ f +]}) (pending_error r) -∗
    run leave (f,r) (λ out, ⌜leave_context model f r h out h⌝ ∗
      trace s h rs (pending_error out))%I.
  Proof.
    iIntros "Hf Hw". destruct r as [a|e].
    - iPoseProof (trace_exit_call s h _ f (Returned a) with "Hw") as "H".
      iApply (run_wand invoke with "H"). iIntros ([x|err]) "(%Hcall & Hr & Hw)".
      + iEval (rewrite return_swap) in "Hw".
        iApply (release s h _ None f _ with "Hf Hw"). iIntros "Hw".
        iApply (release s h rs None x _ with "Hr Hw"). iIntros "Hw".
        iFrame "Hw". iPureIntro. exists (Returned x), h. split; first done.
        split; first done. by exists h.
      + iApply (release s h rs (Some err) f _ with "Hf Hw"). iIntros "Hw".
        iFrame "Hw". iPureIntro. by exists (Raised err), h.
    - iPoseProof (trace_start_handler policy script γ η ρ s h _ e with "Hw") as "H".
      iApply (run_wand (begin_handler γ η ρ) with "H"). iIntros (_) "[Hticket Hw]".
      have Hrs : rs ⊎ {[+ f +]} ⊎ {[+ e +]} = rs ⊎ {[+ e +]} ⊎ {[+ f +]}
        by multiset_solver.
      iEval (rewrite Hrs) in "Hw".
      iPoseProof (trace_exit_call _ h _ f (Raised e) with "Hw") as "H".
      iApply (run_wand invoke with "H"). iIntros ([x|err]) "(%Hcall & Hr & Hw)".
      + iPoseProof (trace_verdict _ h (rs ⊎ {[+ e +]} ⊎ {[+ f +]}) e x with "Hr Hw") as "H".
        iApply (run_wand test with "H"). iIntros (v) "[%Htest Hw]".
        iPoseProof (trace_finish s h rs f e v with "Hf Hticket Hw") as "H".
        iApply (run_wand finish with "H"). iIntros (_) "Hw". iFrame "Hw".
        iPureIntro. exists (Returned x), h. split; first done. by exists v, h.
      + iPoseProof (trace_finish s h rs f e (Raised err) with "Hf Hticket Hw") as "H".
        iApply (run_wand finish with "H"). iIntros (_) "Hw". iFrame "Hw".
        iPureIntro. by exists (Raised err), h.
  Qed.
End Leave.
