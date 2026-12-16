From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack ContextManager.
From SnakeEyes.Iris Require Import Ownership RootList Size ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding Lockstep HandlerAssets ScopedCompletion
  Phases PhaseRuns PhaseWP GetterHeap SavedGlobalModel ManagerHeap ManagerMethod
  ManagerMethodTyping ManagerStack ManagerStackRuns ManagerSafety ManagerOutcome ManagerWitness
  StatementSlots Statements StatementCheck StatementLink StatementGraph StatementConclusion
  StatementRuns WithTailRuns ShadowProgram RescueProgram RaiseProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedPrograms NestedSafety ManagerCallbacks ManagerBounds StatementBindings StatementContract
  StatementSafety RescueHistory RaiseHistory.

Local Open Scope nat_scope.

(* The two programs have identical increment histories. A bare
   raise changes the result after the retry call has completed. *)
Theorem reraise_callbacks_verified fails reject w :
  linked_locals fails reraise_identity reraise_code (rescue_args reject) w
    (reraise_result fails reject w) (rescue_log fails reject w []).
Proof.
  apply (checked_locals fails reraise_identity rescue_names reraise_source reraise_code
    (rescue_args reject) w (rescue_capacity fails reject w) _ _ checked_reraise reraise_sites).
  - apply check_roots_exact. by destruct w,reject; vm_compute.
  - exact (reraise_history handles symbols_here fails reject w []).
  - apply bounded_rescue.
Qed.

Example active_increment :
  linked_locals true 27 reraise_code (rescue_args false) Replaced
    ([2;13;8;8],Raised 13) [13].
Proof. exact (reraise_callbacks_verified true false Replaced). Qed.

Example replacement_increment :
  linked_locals false 27 reraise_code (rescue_args true) Replaced
    ([2;6;8;14],Raised 17) [6].
Proof. exact (reraise_callbacks_verified false true Replaced). Qed.
