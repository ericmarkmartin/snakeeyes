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
  StatementRuns WithTailRuns ShadowProgram ShadowResult RescueProgram.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory NativeCapacity.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  MixedPrograms NestedSafety ManagerCallbacks ManagerBounds StatementBindings StatementContract StatementSafety ShadowHistory RescueHistory.

Local Open Scope nat_scope.

(* A compiled execution exists and every run is safe. In each case
   the final graph, local vector, and result or pending error have
   the public meaning. The history records C increments newest first. *)
Theorem nested_binding_verified fails abort :
  linked_locals fails 22 shadow_code shadow_args (Installed abort)
    (shadow_result fails abort) (shadow_log fails abort []).
Proof.
  apply (checked_locals fails 22 shadow_names shadow_source shadow_code shadow_args
    (Installed abort) (shadow_slots abort) _ _ checked_shadow shadow_sites).
  - apply check_roots_exact. by destruct abort; vm_compute.
  - exact (shadow_history handles symbols_here fails abort []).
  - by destruct abort; repeat constructor.
Qed.

Theorem exception_handler_verified fails reject w :
  linked_locals fails rescue_identity rescue_code (rescue_args reject) w
    (rescue_result fails reject w) (rescue_log fails reject w []).
Proof.
  apply (checked_locals fails rescue_identity rescue_names rescue_source rescue_code
    (rescue_args reject) w (rescue_capacity fails reject w) _ _ checked_rescue rescue_sites).
  - apply check_roots_exact. by destruct w,reject; vm_compute.
  - exact (rescue_history handles symbols_here fails reject w []).
  - apply bounded_rescue.
Qed.

(* Failed exit abandons the answer to the first call, then the saved
   exit calls Echo on 13. Its suppression reaches the final call. *)
Example nested_increments :
  linked_locals false 22 shadow_code shadow_args (Installed false)
    ([2;6;8],Returned 6) [6;13;6] ∧
  linked_locals true 22 shadow_code shadow_args (Installed false)
    ([2;2;8],Returned 2) [2;13].
Proof. split; [exact (nested_binding_verified false false)|exact (nested_binding_verified true false)]. Qed.

(* In the first run x and the caught identity coincide. In the second
   run the handler raises 17 and leaves the earlier increment intact. *)
Example handler_increments :
  linked_locals true rescue_identity rescue_code (rescue_args false) Replaced
    ([2;13;8;8],Returned 13) [13] ∧
  linked_locals false rescue_identity rescue_code (rescue_args true) Replaced
    ([2;6;8;14],Raised 17) [6].
Proof.
  split; [exact (exception_handler_verified true false Replaced)|
    exact (exception_handler_verified false true Replaced)].
Qed.
