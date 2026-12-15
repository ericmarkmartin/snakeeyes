From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result ExceptionStack ContextManager
  ManagerProfile ManagerScript.
From SnakeEyes.Iris Require Import Contract Ownership ContextManager ContextFrames ContextHooks
  ContextScope GraphRead GraphIndicator GraphHandles GraphReplies ManagerMethods ManagerEdit
  Argument Effects Loan Realization RealizeEffects.

Section Calls.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation pool := (callback_pool script).
  Local Notation extra := (script_extra policy script γ).
  Local Notation state := (script_state policy script γ η ρ).
  Local Notation model := (script_model policy script).
  Local Notation discard := (discard_temporary γ).
  Local Notation result := (api_result Id Id).
  Local Notation rest := (λ s, indicator_state ρ (frame_resources γ η extra s)).

  Definition object_callback {A} (answer : object_heap Id -> A -> result) :=
    loan_binding (graph_read γ (λ h a, Some (answer h a))) (graph_reply γ ρ (@Some Id)).

  Lemma realize_object_callback {A} (answer : object_heap Id -> A -> result) :
    realizable (object_callback answer).
  Proof. apply realize_loan; [apply realize_read|apply realize_graph_reply]. Qed.

  Lemma run_object_callback {A} (answer : object_heap Id -> A -> result) s h a :
    reply_id (answer h a) ∈ pool -> state s h None -∗
    run (object_callback answer) a (λ out, ⌜out = answer h a⌝ ∗
      returned_ref (root γ) out ∗ state s h (pending_error out))%I.
  Proof.
    iIntros (Hpool) "Hw".
    iApply (read_current_graph γ id (rest s) (λ h a, Some (answer h a)) a h None
      (answer h a) _ eq_refl with "Hw"). iIntros "Hw".
    have Ht : ∀ y, reply_target (@Some Id) (answer h a) = Some y -> y ∈ pool.
    { destruct (answer h a); by intros y [= <-]. }
    iPoseProof (run_script_reply policy script γ η ρ s h _ _ Ht with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "(-> & Hr & Hw)". iFrame "Hw".
    iSplit; first done. by destruct (answer h a).
  Qed.

  Definition scalar_callback {A X} (answer : X -> api_result A Id) :=
    reindex_binding (graph_reply γ ρ (λ _ : A, None)) answer.

  Lemma realize_scalar_callback {A X} (answer : X -> api_result A Id) :
    realizable (scalar_callback answer).
  Proof. apply realize_reindex, realize_graph_reply. Qed.

  Lemma run_scalar_callback {A X} (answer : X -> api_result A Id) s h x :
    reserved_failure pool (answer x) -> state s h None -∗
    run (scalar_callback answer) x (λ out, ⌜out = answer x⌝ ∗ state s h (pending_error out))%I.
  Proof.
    iIntros (Hpool) "Hw".
    have Ht : ∀ y, reply_target (λ _ : A, None) (answer x) = Some y -> y ∈ pool.
    { destruct (answer x); by intros y [= <-]. }
    iPoseProof (run_script_reply policy script γ η ρ s h _ _ Ht with "Hw") as "H".
    iApply (run_wand (graph_reply γ ρ (λ _ : A, None)) with "H").
    by iIntros (out) "($ & _ & $)".
  Qed.

  Definition script_enter_call :=
    cleanup_binding (object_callback (enter_event policy script)) discard.
  Definition script_exit_call := object_callback (exit_event policy script).
  Definition script_test_call :=
    cleanup_binding (scalar_callback (λ a, truth_reply script a.1 a.2))
      (reindex_binding discard snd).
  Definition script_body_call :=
    cleanup_binding (loan_binding (script_edit script γ) (scalar_callback (body_reply script))) discard.

  Lemma realize_enter_call : realizable script_enter_call.
  Proof. apply realize_cleanup; [apply realize_object_callback|apply realize_discard]. Qed.

  Lemma realize_exit_call : realizable script_exit_call.
  Proof. apply realize_object_callback. Qed.

  Lemma realize_test_call : realizable script_test_call.
  Proof.
    apply realize_cleanup; [apply realize_scalar_callback|apply realize_reindex, realize_discard].
  Qed.

  Lemma realize_body_call : realizable script_body_call.
  Proof.
    apply realize_cleanup; last apply realize_discard.
    apply realize_loan; [apply realize_script_edit|apply realize_scalar_callback].
  Qed.

  Lemma enter_call_spec s :
    ⊢ invoke_enter_spec model (state s) (root γ) script_enter_call.
  Proof.
    iIntros "!>" (f h) "Hf Hw".
    iPoseProof (run_object_callback (enter_event policy script) s h f
      (enter_reserved script _) with "Hw") as "H".
    iApply (run_wand (object_callback (enter_event policy script)) with "H").
    iIntros (out) "(-> & Hr & Hw)".
    iPoseProof (run_temporary γ η ρ id extra s h _ f with "Hf Hw") as "H".
    iApply (run_wand discard with "H"). iIntros (_) "Hw". iExists h. by iFrame.
  Qed.

  Lemma exit_call_spec :
    ⊢ exit_hook_spec model γ η ρ id extra script_exit_call.
  Proof.
    iIntros "!>" (s f args h Hready) "Hf Hw".
    iPoseProof (run_object_callback (exit_event policy script) s h (f,args)
      (exit_reserved script _ _) with "Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "(-> & Hr & Hw)".
    iExists h. by iFrame.
  Qed.

  Lemma test_call_spec s :
    ⊢ scoped_test_spec model state (root γ) s script_test_call.
  Proof.
    iIntros "!>" (e x h) "Hx Hw".
    iPoseProof (run_scalar_callback (λ a : Id * Id, truth_reply script a.1 a.2)
      (push_frame (Some e) s) h (e,x) (truth_reserved script e x) with "Hw") as "H".
    iApply (run_wand (scalar_callback _) with "H"). iIntros (out) "[-> Hw]".
    iPoseProof (run_temporary γ η ρ id extra _ h _ x with "Hx Hw") as "H".
    iApply (run_wand discard with "H"). iIntros (_) "Hw". iExists h. by iFrame.
  Qed.

  Lemma body_call_spec s :
    ⊢ body_spec (state s) (root γ) (script_body script) (λ _, emp%I) script_body_call.
  Proof.
    iIntros "!>" (x h) "Hx Hw".
    iPoseProof (run_script_edit policy script γ η ρ s h x with "Hw") as "H".
    iApply (run_wand (script_edit script γ) with "H"). iIntros (y) "[-> Hw]".
    iPoseProof (run_scalar_callback (body_reply script) s (edit_exit script h) x
      (body_reserved script x) with "Hw") as "H".
    iApply (run_wand (scalar_callback _) with "H"). iIntros (out) "[-> Hw]".
    iPoseProof (run_temporary γ η ρ id extra _ _ _ x with "Hx Hw") as "H".
    iApply (run_wand discard with "H"). iIntros (_) "Hw".
    iExists (edit_exit script h). iFrame. iSplit; first done. by destruct (body_reply script x).
  Qed.
End Calls.
