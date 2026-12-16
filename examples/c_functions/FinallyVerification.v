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
  StatementRuns WithTailRuns ShadowProgram RescueProgram FinallyProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedPrograms NestedSafety ManagerCallbacks ManagerBounds StatementBindings StatementContract
  StatementSafety FinallyHistory.

Local Open Scope nat_scope.

(* Each checked program can complete and every run is safe. The
   newest-first history records the arguments of the increments
   made by the generated C Echo body. *)
Theorem final_callbacks_verified form fails reject w :
  linked_locals fails (final_identity form) (final_code form) (rescue_args reject) w
    (final_result form fails reject w) (final_log form fails reject w []).
Proof.
  apply (checked_locals fails (final_identity form) rescue_names (final_source form)
    (final_code form) (rescue_args reject) w (final_capacity form fails reject w)
    _ _ (checked_final form) (final_sites form)).
  - apply check_roots_exact. by destruct form,w,reject; vm_compute.
  - exact (final_history handles symbols_here form fails reject w []).
  - apply bounded_final.
Qed.

(* The body and cleanup both call Echo on 2. The saved exit calls
   Echo on 12 between them. Only one answer escapes. *)
Example normal_cleanup_increments :
  linked_locals false 24 (final_code DiscardAnswer) (rescue_args false) (Installed false)
    ([2;2;8;8],Returned 2) [2;12;2].
Proof. exact (final_callbacks_verified DiscardAnswer false false (Installed false)). Qed.

(* After the same failed entry, discarding the callback result
   restores the exception. An explicit return overrides it. *)
Example suspended_increments :
  linked_locals true 24 (final_code DiscardAnswer) (rescue_args false) Replaced
    ([2;13;8;8],Raised 13) [13] ∧
  linked_locals true 25 (final_code ReturnInstead) (rescue_args false) Replaced
    ([2;13;8;8],Returned 8) [8].
Proof.
  split; [exact (final_callbacks_verified DiscardAnswer true false Replaced)|
    exact (final_callbacks_verified ReturnInstead true false Replaced)].
Qed.

(* A failed exit after Echo(6) leaves x set to 6. The cleanup raises
   17. The innermost handler can still call Echo on x. *)
Example changed_local_increments :
  linked_locals false 25 (final_code ReturnInstead) (rescue_args true) Replaced
    ([2;6;8;14],Raised 17) [6] ∧
  linked_locals false 26 (final_code RecoverAgain) (rescue_args true) Replaced
    ([2;6;8;14],Returned 6) [6;6].
Proof.
  split; [exact (final_callbacks_verified ReturnInstead false true Replaced)|
    exact (final_callbacks_verified RecoverAgain false true Replaced)].
Qed.
