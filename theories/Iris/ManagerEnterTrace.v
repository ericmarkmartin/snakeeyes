From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result ExceptionStack ContextManager
  ManagerProfile ManagerScript ManagerRun.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection Tracing RootList
  GraphRead GraphRoots GraphHandles GraphIndicator GraphReplies CountedGraph ExceptionStack
  ContextManager ContextFrames ContextScope ContextHooks ManagerMethods ManagerEdit
  ManagerCalls ManagerGraph ManagerSetup ManagerTrace ManagerLookupTrace ManagerCallTrace.

Definition pair_roots `{Countable Id} (rs : gmultiset Id) (out : api_result (Id * Id) Id) :=
  match out with
  | Returned (f,g) => rs ⊎ {[+ f +]} ⊎ {[+ g +]}
  | Raised _ => rs
  end.

Section Enter.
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
  Local Notation lookup := (lookup_manager policy γ ρ).
  Local Notation prepare := (capture_binding discard lookup).
  Local Notation invoke := (script_enter_call policy script γ ρ).
  Local Notation start := (enter_binding prepare invoke discard).
  Local Notation refs := (pair_refs (root γ)).
  Local Notation release := (trace_drop policy script γ η ρ).

  Lemma trace_capture s h rs x :
    root γ x -∗ trace s h (rs ⊎ {[+ x +]}) None -∗ run prepare x (λ out,
      ∃ after, ⌜capture model x h out after⌝ ∗ refs out ∗
        trace s after (pair_roots rs out) (pending_error out))%I.
  Proof.
    iIntros "Hx Hw".
    iPoseProof (trace_lookup policy script γ η ρ s h _ EnterMethod x with "Hx Hw") as "H".
    iApply (run_wand lookup with "H"). iIntros ([f|e]) "H"; last first.
    { iDestruct "H" as (mid Hen) "(Hx & _ & Hw)".
      iApply (release s mid rs (Some e) x _ with "Hx Hw"). iIntros "Hw".
      iExists mid. iFrame. iPureIntro. by eapply EnterLookupFailed; [exact Hen|]. }
    iDestruct "H" as (first Hen) "(Hx & Hf & Hw)".
    iPoseProof (trace_lookup policy script γ η ρ s first _ ExitMethod x with "Hx Hw") as "H".
    iApply (run_wand lookup with "H"). iIntros ([g|e]) "H".
    - iDestruct "H" as (mid Hex) "(Hx & Hg & Hw)".
      have Hrs : receipt (receipt (rs ⊎ {[+ x +]}) (Returned f)) (Returned g) =
        (rs ⊎ {[+ f +]} ⊎ {[+ g +]}) ⊎ {[+ x +]} by simpl; multiset_solver.
      iEval (rewrite Hrs) in "Hw".
      iApply (release s mid _ None x _ with "Hx Hw"). iIntros "Hw".
      iExists mid. iFrame. iPureIntro. by eapply Captured; [exact Hen|exact Hex|].
    - iDestruct "H" as (mid Hex) "(Hx & _ & Hw)".
      iApply (release s mid (rs ⊎ {[+ x +]}) (Some e) f _ with "Hf Hw"). iIntros "Hw".
      iApply (release s mid rs (Some e) x _ with "Hx Hw"). iIntros "Hw".
      iExists mid. iFrame. iPureIntro.
      eapply ExitLookupFailed with (cleanup := mid); [exact Hen|exact Hex|done|done].
  Qed.

  Lemma trace_invoke_enter s h rs f :
    root γ f -∗ trace s h (rs ⊎ {[+ f +]}) None -∗ run invoke f (λ out,
      ⌜out = enter_event policy script h f⌝ ∗ returned_ref (root γ) out ∗
        trace s h (receipt rs out) (pending_error out))%I.
  Proof.
    iIntros "Hf Hw".
    iPoseProof (trace_object_callback policy script γ η ρ (enter_event policy script) s h _ f
      (enter_reserved script _) with "Hw") as "H".
    iApply (run_wand (object_callback γ ρ (enter_event policy script)) with "H").
    iIntros (out) "(%Hout & Hr & Hw)". iEval (rewrite return_swap) in "Hw".
    iApply (release s h _ _ f _ with "Hf Hw"). iIntros "Hw". by iFrame.
  Qed.

  Lemma trace_enter s h rs x :
    root γ x -∗ trace s h (rs ⊎ {[+ x +]}) None -∗ run start x (λ out,
      ∃ after, ⌜enter_context model x h out after⌝ ∗ refs out ∗
        trace s after (pair_roots rs out) (pending_error out))%I.
  Proof.
    iIntros "Hx Hw".
    iPoseProof (trace_capture s h rs x with "Hx Hw") as "H".
    iApply (run_wand prepare with "H"). iIntros ([[f g]|e]) "H"; last first.
    { iDestruct "H" as (mid Hc) "[_ Hw]". iExists mid. iFrame.
      iPureIntro. by apply CaptureFailed. }
    iDestruct "H" as (mid Hc) "([Hf Hg] & Hw)".
    have Hrs : pair_roots rs (Returned (f,g)) = (rs ⊎ {[+ g +]}) ⊎ {[+ f +]}
      by simpl; multiset_solver.
    iEval (rewrite Hrs) in "Hw".
    iPoseProof (trace_invoke_enter s mid _ f with "Hf Hw") as "H".
    iApply (run_wand invoke with "H"). iIntros ([v|e]) "(%Hen & Hr & Hw)".
    - iExists mid. iFrame. iPureIntro. eapply Entered; [exact Hc|by split].
    - iApply (release s mid rs (Some e) g _ with "Hg Hw"). iIntros "Hw".
      iExists mid. iFrame. iPureIntro. eapply EnterFailed with (mid := mid);
        [exact Hc|by split|done].
  Qed.

  Lemma trace_body s h rs x :
    root γ x -∗ trace s h (rs ⊎ {[+ x +]}) None -∗
    run (script_body_call script γ ρ) x (λ out,
      ⌜out = body_reply script x⌝ ∗ trace s (edit_exit script h) rs (pending_error out))%I.
  Proof.
    iIntros "Hx Hw".
    iPoseProof (trace_edit policy script γ η ρ s h _ x with "Hw") as "H".
    iApply (run_wand (script_edit script γ) with "H"). iIntros (y) "[-> Hw]".
    iPoseProof (trace_scalar_callback policy script γ η ρ (body_reply script) s
      (edit_exit script h) _ x (body_reserved script x) with "Hw") as "H".
    iApply (run_wand (scalar_callback γ ρ _) with "H"). iIntros (out) "[-> Hw]".
    iApply (release s (edit_exit script h) rs _ x _ with "Hx Hw").
    iIntros "Hw". by iFrame.
  Qed.
End Enter.
