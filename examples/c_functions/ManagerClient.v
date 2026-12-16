From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Interop NativeExamples
  CallStack CallExecution Attributes ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Contract Ownership Size Interop ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding StackWP StackProgram SortCheck
  InvocationContracts GetterHeap SavedGlobalModel ManagerStack ManagerSimple ManagerAssets
  ManagerLink ManagerProjection ManagerSimulation ManagerHeap ManagerMethod ManagerMethodTyping
  Phases PhaseWP ManagerControl ManagerMethodSafety ManagerPublic PublicBinding.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  NormalizedCallbacks ServiceCallbacks GetterHistory ManagerCallbacks.

Local Open Scope nat_scope.

Definition compiled_with ptr syms c :=
  manager_program (manager_calls (compiled_manager ptr syms c) outer_scope (compiled_config c) 7).

Section Client.
  Variable ptr : pointers nat.
  Variable syms : symbols.
  Variable c : manager_case.
  Local Notation p := (compiled_manager ptr syms c).
  Local Notation model := (stack_context p outer_scope (compiled_config c)).
  Local Notation body := (stack_block p outer_scope 7).
  Local Notation high := (manager_program_at c).
  Local Notation public := (stack_context high outer_scope (manager_config c)).
  Local Notation code := (stack_block high outer_scope 7).

  Context `{!objectsG Σ nat, !ghost_mapG Σ nat (handler_stack nat),
    !invGS Σ, !ghost_varG Σ (machine_state manager_memory nat)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Local Notation extra := (λ v, method_resources (Aux:=list nat) syms (manager_extra γ) v None).
  Local Notation rt := (managed_runtime γ η δ manager_public extra outer_scope).
  Local Notation hold := (root γ).
  Local Notation entry := (job_binding δ (compiled_with ptr syms c)).

  Theorem compiled_with_link :
    ⊢ context_spec model rt hold body hold entry.
  Proof.
    iApply (link_direct_manager p outer_scope (compiled_config c) 7 γ η δ manager_public extra).
    - intros v. by exists (global_plain []).
    - intros v r. exact (ready_exit_inputs c (erase v) r).
    - done.
    - apply overlay_direct. exact direct_special.
    - intros which x v. by exists (global_plain []).
    - apply (overlay_verdict erase service_fixed _ manager_heap).
      + by intros.
      + intros [[u l] σ] [[w k] τ] [Hl Hσ] Hw.
        cbn [fst snd erase] in *. by subst.
      + apply simple_verdict.
    - iIntros "!>" (t). iApply (compiled_manager_link ptr syms c γ δ t).
  Qed.

  (* The caller sees the same contract as in the abstract example.
     The private state contains the actual method table, heap history,
     increment log, machine token and enclosing handled slots. *)
  Theorem checked_manager_client :
    ⊢ context_spec public (public_state erase (installed syms) rt) hold code hold entry.
  Proof.
    iApply (project_context_spec erase (installed syms) public model code body rt hold hold).
    - intros x v r u Hvalid Hrun.
      destruct (compiled_manager_project ptr syms c x v r u Hvalid Hrun) as [Hproject Hstable].
      split; first done. by eapply stable_table.
    - iApply compiled_with_link.
  Qed.
End Client.
