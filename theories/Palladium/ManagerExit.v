From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack Attributes
  ContextManager Interop CallStack CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Ownership Reference RootList Methods
  Size Interop ExceptionStack ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Language Execution Binding Lockstep SequentialWP
  StackWP HandlerAssets Phases PhaseWP PrimitiveJob ManagerControl ManagerStack.
From SnakeEyes.Palladium Require Import ExpressionEntry DispatchFollow ManagerAssets ManagerCalls ScopeLoan.

Section Jobs.
  Context {W Slot Frame Native C K : Type} `{Countable Id, !objectsG Σ Id,
    !ghost_mapG Σ nat (handler_stack Id), !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable p : handler_stack Id -> procedures W Id Id Frame Native C K.
  Variable s : handler_stack Id.
  Variable config : manager_services W Id Slot.
  Variable block : Id.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation model := (stack_context p s config).
  Local Notation jobs := (manager_calls p s config block).
  Local Notation body := (stack_block p s block).
  Local Notation hold := (root γ).
  Local Notation managed := (managed_runtime γ η δ heap extra).
  Local Notation ticket := (frame_ticket η).
  Local Notation core := (graph_runtime heap γ id (λ w _, extra w)).
  Local Notation shared := (physical δ core).
  Local Notation linked t := (call_spec (stack_semantics (p t)) shared hold (stack_call (p t) δ)).

  Local Notation args r w := (exit_parameters (none_value config) (exit_args model w r)).

  Section Calls.
  Variable loan : handler_stack Id -> W -> iProp Σ.
  Variable kept : handler_stack Id -> iProp Σ.
  Hypothesis Hsplit : scope_split γ η extra loan kept.
  Local Notation service t := (graph_runtime heap γ id (λ w _,loan t w)).
  Local Notation scoped t := (call_spec (stack_semantics (p t)) (physical δ (service t))
    hold (stack_call (p t) δ)).

  (* A fresh set of loans is provided after clearing the indicator.
     The saved frame ticket never becomes a call argument. *)
  Theorem stack_exit_scoped :
    exit_inputs_ready heap model (none_value config) ->
    (□ ∀ t, scoped t) -∗
    scoped_exit_spec model managed ticket hold s (job_binding δ (exit_job jobs)).
  Proof.
    iIntros (Hlive) "#Hlink !>". iIntros (saved r w) "Hf [(Ht & Hg & Hextra) Hs]".
    iAssert ⌜Forall (live (heap w)) (args r w)⌝%I as %Hargs.
    { destruct r as [a|e].
      - iPureIntro. by apply (Hlive w (Returned a)).
      - iDestruct (pending_live with "Hg") as %He.
        iPureIntro. by apply (Hlive w (Raised e)). }
    iApply (wp_setup (enter_exit p s config r) (stack_sequence (p (exit_stack s r)))
      (λ xs, Dispatching saved xs []) δ (w,pending r) with "Ht").
    { exists (args r w),(w,None). done. }
    iIntros (xs u [_ [-> ->]]) "Ht".
    iMod (suspend_exit γ η _ s r with "Hg Hs") as "(Hg & Hs & Hticket)".
    iMod (loan_arguments γ _ _ _ Hargs with "Hg") as "[Hg Hargs]". iModIntro.
    iPoseProof ("Hlink" $! (exit_stack s r)) as "#Hcall".
    iApply (wp_manager_loan p γ η δ heap extra loan kept Hsplit (exit_stack s r) saved (args r w) w
      with "Hcall Hf Hargs [Ht Hg Hextra Hs]"); first by iFrame.
    iIntros (out u Hstep) "Hf Hr Hstate". iModIntro.
    iExists u. iFrame. iPureIntro. by destruct r.
  Qed.
  End Calls.

  Theorem stack_exit :
    exit_inputs_ready heap model (none_value config) ->
    (□ ∀ t, linked t) -∗
    scoped_exit_spec model managed ticket hold s (job_binding δ (exit_job jobs)).
  Proof. exact (stack_exit_scoped _ _ (retain_scope γ η extra)). Qed.
End Jobs.
