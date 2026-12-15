From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Tracing Result ExceptionStack ContextManager
  ManagerProfile ManagerScript ManagerRun.
From SnakeEyes.Iris Require Import Contract Ownership Reference Collection Tracing RootList
  GraphRead GraphRoots GraphHandles GraphIndicator GraphReplies CountedGraph ExceptionStack
  ContextManager ContextFrames ContextScope ContextHooks ManagerMethods ManagerEdit
  ManagerCalls ManagerGraph ManagerSetup ManagerTrace ManagerEnterTrace ManagerExitTrace Realization.

Section Sweep.
  Context `{Countable Id, !Infinite Id, !objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !ghost_varG Σ (option Id)}.
  Variable policy : manager_policy Id.
  Variable script : manager_script Id.
  Variable γ : object_names.
  Variable η ρ : gname.
  Local Notation cls := (bound_class policy).
  Local Notation model := (script_model policy script).
  Local Notation discard := (discard_temporary γ).
  Local Notation trace := (manager_trace policy script γ η ρ).
  Implicit Types (h : object_heap Id) (rs : gmultiset Id) (s : handler_stack Id)
    (err : option Id) (x : Id).
  Local Notation start := (enter_binding (capture_binding discard (lookup_manager policy γ ρ))
    (script_enter_call policy script γ ρ) discard).
  Local Notation execute := (script_body_call script γ ρ).
  Local Notation leave := (leave_binding discard
    (managed_exit model γ η ρ id (script_extra policy script γ) (script_exit_call policy script γ ρ))
    (script_test_call script γ ρ) (finish_context γ η ρ)).

  (* The same binding has a stronger implementation-side rule. From
     setup through the final cleanup every temporary root balances. *)
  Lemma trace_script_manager s h rs x :
    root γ x -∗ trace s h (rs ⊎ {[+ x +]}) None -∗
    run (script_manager policy script γ η ρ) x (λ out, ∃ after,
      ⌜with_context model (script_body script) x h out after⌝ ∗
      trace s after rs (pending_error out))%I.
  Proof.
    iIntros "Hx Hw".
    iPoseProof (trace_enter policy script γ η ρ s h rs x with "Hx Hw") as "H".
    iApply (run_wand start with "H"). iIntros ([[saved value]|e]) "H"; last first.
    { iDestruct "H" as (mid Hen) "[_ Hw]". iExists mid. iFrame "Hw".
      iPureIntro. by apply SetupFailed. }
    iDestruct "H" as (ready Hen) "([Hsaved Hvalue] & Hw)".
    iPoseProof (trace_body policy script γ η ρ s ready (rs ⊎ {[+ saved +]}) value
      with "Hvalue Hw") as "H".
    iApply (run_wand execute with "H"). iIntros (r) "[%Hr Hw]".
    iPoseProof (trace_leave policy script γ η ρ s (edit_exit script ready) rs saved r
      with "Hsaved Hw") as "H".
    iApply (run_wand leave with "H"). iIntros (out) "[%Hl Hw]".
    iExists (edit_exit script ready). iFrame. iPureIntro.
    eapply RunBody; [exact Hen| |exact Hl]. by split.
  Qed.

  Lemma execute_manager_trace s h rs x :
    root γ x -∗ trace s h (rs ⊎ {[+ x +]}) None ==∗
    trace s (manager_run policy script x h).2 rs (pending_error (manager_run policy script x h).1).
  Proof.
    iIntros "Hx Hw". iPoseProof (trace_script_manager s h rs x with "Hx Hw") as "H".
    iMod (realize_script_manager policy script γ η ρ x _ with "H") as (out after Hstep) "Hw".
    apply manager_run_exact in Hstep. by rewrite Hstep.
  Qed.

  Lemma sweep_trace s h rs err :
    let roots := with_indicator rs err in
    trace s h rs err ==∗
    trace s (sweep h roots) rs err ∗ retired_facts γ (candidates h roots).
  Proof.
    iIntros (roots) "(Hs & Hv & Hc & Hr & Hall & Hsupport & %Hvalid)".
    destruct Hvalid as [(d & bases & Hd & Hkind) Hne].
    iAssert ⌜cls ∈ mark h roots⌝%I as %Hmarked.
    { iEval (rewrite /manager_support list_roots_cons) in "Hsupport".
      iDestruct "Hsupport" as "[Hcls _]". by iApply (root_marked with "Hs Hcls"). }
    iMod (trace_sweep γ h roots with "[$Hs $Hall]") as "([Hs Hall] & $ & _)".
    iModIntro. iFrame "Hs Hv Hc Hr Hall Hsupport". iPureIntro. split; last done.
    exists d, bases. split; last done. by apply sweep_record.
  Qed.

  Lemma execute_and_sweep s h rs x :
    let step := manager_run policy script x h in
    let err := pending_error step.1 in
    let roots := with_indicator rs err in
    root γ x -∗ trace s h (rs ⊎ {[+ x +]}) None ==∗
    trace s (sweep step.2 roots) rs err ∗ retired_facts γ (candidates step.2 roots).
  Proof.
    iIntros (step err roots) "Hx Hw".
    iMod (execute_manager_trace s h rs x with "Hx Hw") as "Hw".
    by iApply (sweep_trace with "Hw").
  Qed.
End Sweep.
