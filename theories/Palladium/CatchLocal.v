From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionCalls
  StatementSlots Statements StatementFinally StatementRaise CatchSlot CatchSource
  CatchStack CatchHeap CatchProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* def caught_local(fail, probe, target, use, cleanup, base, x):
       try: return fail(x)
       except probe(target) as err:
           try: return use(err)
           finally: cleanup(err)
       except probe(base) as err:
           try: raise
           finally: cleanup(err)
   Each clause introduces a distinct temporary local. The guards
   themselves see the caller layout, including the second guard. *)
Definition bound_names := ["fail";"probe";"target";"use";"cleanup";"base";"x"].
Definition extended_names := "err"::bound_names.
Definition inspect_local := call_guard "cleanup" "err".
Definition use_local := Stmt.Finally (return_argument "use" "err") (Stmt.Run inspect_local).
Definition propagate_local := Stmt.Finally Stmt.Raise (Stmt.Run inspect_local).
Definition match_base :=
  Catch.WhenAs (call_guard "probe" "base") "err" propagate_local Catch.Unhandled.
Definition match_target :=
  Catch.WhenAs (call_guard "probe" "target") "err" use_local match_base.
Definition protected_local := return_argument "fail" "x".
Definition bound_source := Catch.Try protected_local match_target.
Definition bound_identity := 41.

Definition call_err i := Stmt.Finish (local_call i 0).
Definition bound_code :=
  Catch.Compiled (Stmt.Finish (local_call 0 6))
    (Catch.CheckAs (local_call 1 2) (Stmt.Ensure ResumeExit (call_err 4) (call_err 5))
      (Catch.CheckAs (local_call 1 5) (Stmt.Ensure ResumeExit Stmt.Propagate (call_err 5))
        Catch.Escape)).

Lemma bound_checked : check_try catch_table bound_names 7 bound_source = Some bound_code.
Proof. done. Qed.

(* The old frame has no unbound marker. Restoring x after cleanup
   would give it a value in cases where Python deletes the name. *)
Example bound_collision :
  check_try catch_table bound_names 7
    (Catch.Try protected_local
      (Catch.WhenAs (call_guard "probe" "target") "x" protected_local Catch.Unhandled)) = None.
Proof. done. Qed.

Example bound_out_of_scope :
  check_try catch_table bound_names 7
    (Catch.Try protected_local
      (Catch.WhenAs (call_guard "probe" "target") "err" use_local
        (Catch.Otherwise (return_argument "use" "err")))) = None.
Proof. done. Qed.

Inductive bound_case := GiveBack | FailedUse | FailedCleanup | PropagateAgain
  | FailedPropagation | NeitherTarget.

Definition take_first c := match c with GiveBack | FailedUse | FailedCleanup => true | _ => false end.
Definition target_type c := if take_first c then 31 else 32.
Definition base_type c := match c with NeitherTarget => 32 | _ => 30 end.
Definition use_id c := match c with FailedUse => 14 | _ => 8 end.
Definition cleanup_id c := match c with FailedCleanup | FailedPropagation => 14 | _ => 8 end.
Definition bound_args c := [14;8;target_type c;use_id c;cleanup_id c;base_type c;6].
Definition extended_args c := 13 :: bound_args c.

Lemma no_input_exception c : 13 ∉ bound_args c.
Proof. apply (proj1 (bool_decide_eq_true (13 ∉ bound_args c))). by destruct c. Qed.

Definition bound_answer c : api_result nat nat :=
  match c with
  | GiveBack => Returned 13
  | FailedUse | FailedCleanup | FailedPropagation => Raised 17
  | PropagateAgain | NeitherTarget => Raised 13
  end.
Definition bound_result c := (bound_args c,bound_answer c).
Definition bound_after c :=
  match c with
  | FailedUse | FailedCleanup | FailedPropagation => mark_context FailedGuard unlinked
  | _ => unlinked
  end.

Definition bound_action :=
  try_effect effective checked_context catch_table inactive_unavailable
    catch_model catch_scope bound_names bound_source.
Definition bound_program :=
  catch_stack checked_stack catch_scope unused_managers id catch_table inactive_unavailable
    catch_model bound_code.
