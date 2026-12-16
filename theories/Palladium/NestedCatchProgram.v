From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine StatementSlots
  Statements StatementFinally StatementRaise CatchHeap CatchProgram
  NestedCatch NestedCatchRuns NestedCatchStack.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* def layered(fail, first, second, echo, x):
       try:
           return fail(x)
       except echo(first) as outer:
           try:
               try:
                   return fail(outer)
               except echo(second) as inner:
                   return echo(inner)
           finally:
               echo(outer)      # ResumeExit
               # or: raise      # OverrideExit, instead of the call
   The first error is 13. Raising 17 inside that handler records
   context 13. The second handler can return 17 as an ordinary value. *)
Definition layered_names := ["fail";"first";"second";"echo";"x"].
Definition outer_names := "outer"::layered_names.
Definition inner_names := "inner"::outer_names.
Definition outer_subject := Suite.Return (call_guard "fail" "x").
Definition inner_subject := Suite.Return (call_guard "fail" "outer").
Definition inner_guard := call_guard "echo" "second".
Definition inner_arm := Suite.Return (call_guard "echo" "inner").
Definition inner_source :=
  Suite.Try inner_subject (Suite.Guard inner_guard (Some "inner") inner_arm Suite.Escape).
Definition layered_cleanup mode : Suite.source string :=
  match mode with
  | ResumeExit => Suite.Return (call_guard "echo" "outer")
  | OverrideExit => Suite.Raise
  end.
Definition outer_guard := call_guard "echo" "first".
Definition layered_source mode :=
  Suite.Try outer_subject (Suite.Guard outer_guard (Some "outer")
    (Suite.Finally mode inner_source (layered_cleanup mode)) Suite.Escape).

Definition layered_call f x : Suite.code := Suite.Leaf (Stmt.Finish (local_call f x)).
Definition inner_code : Suite.code :=
  Suite.Try (layered_call 1 0)
    (Suite.Guard (local_call 4 3) true (layered_call 5 0) Suite.Escape).
Definition layered_tail mode : Suite.code :=
  match mode with
  | ResumeExit => layered_call 4 0
  | OverrideExit => Suite.Leaf Stmt.Propagate
  end.
Definition layered_code mode : Suite.code :=
  Suite.Try (layered_call 0 4) (Suite.Guard (local_call 3 1) true
    (Suite.Finally mode inner_code (layered_tail mode)) Suite.Escape).
Definition layered_identity mode := match mode with ResumeExit => 40 | OverrideExit => 41 end.

Lemma layered_checked mode :
  lower_suite catch_table layered_names 5 (layered_source mode) = Some (layered_code mode).
Proof. by destruct mode. Qed.

(* Even a handler whose type cannot match must lower. In particular,
   this profile rejects reusing the outer target, and cleanup runs
   without access to a local that was removed at the end of an arm. *)
Example colliding_inner_rejected :
  lower_suite catch_table layered_names 5
    (Suite.Try outer_subject (Suite.Guard outer_guard (Some "outer")
      (Suite.Try inner_subject (Suite.Guard inner_guard (Some "outer")
        (Suite.Return (Expr.Local "outer")) Suite.Escape)) Suite.Escape)) = None.
Proof. done. Qed.

Example escaped_inner_rejected :
  lower_suite catch_table outer_names 6 (Suite.After inner_source (Expr.Local "inner")) = None.
Proof. done. Qed.

Inductive inner_pattern := ExactSecond | BaseSecond | TupleSecond | WrongSecond | EmptySecond.
Definition second_id kind :=
  match kind with
  | ExactSecond => 39 | BaseSecond => 30 | TupleSecond => 34
  | WrongSecond => 31 | EmptySecond => 35
  end.
Definition layered_args kind := [14;31;second_id kind;8;6].
Definition with_outer kind := 13::layered_args kind.
Definition with_inner kind := 17::with_outer kind.
Definition inside_inner := push_frame (Some 17) caught.
Definition layered_after := mark_context FailedGuard unlinked.
Definition second_matches kind :=
  match kind with WrongSecond | EmptySecond => false | _ => true end.
Definition inner_answer kind : api_result nat nat :=
  if second_matches kind then Returned 17 else Raised 17.
Definition layered_answer mode kind : api_result nat nat :=
  if second_matches kind then
    match mode with ResumeExit => Returned 17 | OverrideExit => Raised 13 end
  else Raised 17.
Definition layered_result mode kind := (layered_args kind,layered_answer mode kind).
Definition layered_action mode :=
  suite_effect effective checked_context catch_table inactive_unavailable catch_model
    catch_scope layered_names (layered_source mode).
Definition layered_program mode :=
  suite_stack checked_stack catch_scope unused_managers id catch_table
    inactive_unavailable catch_model (layered_code mode).
