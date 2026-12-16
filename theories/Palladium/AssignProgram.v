From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine StatementSlots
  Statements StatementAssign StatementRaise CatchHeap CatchProgram
  NestedCatch NestedCatchRuns NestedCatchStack NestedCatchProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The named temporary is local to the inner protected suite.
   The Python regression spells out its deletion on every exit.

   def write(fail, first, kind, transform, use, echo, current):
       try:
           return fail(current)
       except echo(first) as err:
           try:
               saved = echo(err)
               current = transform(saved)
               use(current)
               return echo(current)
           except echo(kind):
               return echo(current)
*)
Definition write_names := ["fail";"first";"kind";"transform";"use";"echo";"current"].
Definition write_caught_names := "err"::write_names.
Definition prepared_names := "saved"::write_caught_names.
Definition write_start := Suite.Return (call_guard "fail" "current").
Definition return_current := Suite.Return (call_guard "echo" "current").
Definition use_current := Suite.Do (call_guard "use" "current") return_current.
Definition replace_current :=
  Suite.Assign "current" (call_guard "transform" "saved") use_current.
Definition save_current := Suite.Assign "saved" (call_guard "echo" "err") replace_current.
Definition write_guard := call_guard "echo" "kind".
Definition recover_current := Suite.Guard write_guard None return_current Suite.Escape.
Definition write_inner := Suite.Try save_current recover_current.
Definition write_handlers :=
  Suite.Guard (call_guard "echo" "first") (Some "err") write_inner Suite.Escape.
Definition write_source := Suite.Try write_start write_handlers.

Definition write_try : Suite.code :=
  Suite.Evaluate (local_call 6 0) (LocalStore.Save None)
    (Suite.Evaluate (local_call 5 0) (LocalStore.Save (Some 8))
      (Suite.Evaluate (local_call 6 8) LocalStore.Discard (layered_call 7 8))).
Definition write_code : Suite.code :=
  Suite.Try (layered_call 0 6) (Suite.Guard (local_call 5 1) true
    (Suite.Try write_try (Suite.Guard (local_call 6 3) false (layered_call 6 7) Suite.Escape))
    Suite.Escape).
Definition write_identity := 40.

Lemma write_checked :
  lower_suite catch_table write_names 7 write_source = Some write_code.
Proof. done. Qed.

(* The new name is unavailable in its own RHS and after its
   protected suite. A previously assigned name is available in both. *)
Example read_before_store :
  lower_suite catch_table write_names 7
    (Suite.Assign "saved" (Expr.Local "saved") return_current) = None.
Proof. done. Qed.

Example read_cleared_store :
  lower_suite catch_table write_caught_names 8 (Suite.Try save_current
    (Suite.Always (Suite.Return (Expr.Local "saved")))) = None.
Proof. done. Qed.

Example read_previous_value :
  lower_suite catch_table write_names 7
    (Suite.Assign "current" (Expr.Local "current") return_current) =
    Some (Suite.Evaluate [ReadLocal 6] (LocalStore.Save (Some 6)) (layered_call 5 6)).
Proof. done. Qed.

Inductive failure_site := InTransform | InUse | NoFailure.
Record write_case := WriteCase {
  failure_at : failure_site;
  handles_second : bool;
  initially_same : bool
}.
Definition initial_current c := if initially_same c then 13 else 6.
Definition transformed c := match failure_at c with InTransform => initial_current c | _ => 13 end.
Definition transform_id c := match failure_at c with InTransform => 14 | _ => 8 end.
Definition use_object c := match failure_at c with InUse => 14 | _ => 8 end.
Definition second_type c := if handles_second c then 39 else 31.
Definition write_slots c v := [14;31;second_type c;transform_id c;use_object c;8;v].
Definition write_args c := write_slots c (initial_current c).
Definition written c := write_slots c (transformed c).
Definition write_attempt c : api_result nat nat :=
  match failure_at c with NoFailure => Returned 13 | _ => Raised 17 end.
Definition write_reply c :=
  match failure_at c with
  | NoFailure => Returned 13
  | _ => if handles_second c then Returned (transformed c) else Raised 17
  end.
Definition write_after c := match failure_at c with NoFailure => unlinked | _ => layered_after end.
Definition write_result c := (written c,write_reply c).
Definition write_action :=
  suite_effect effective checked_context catch_table inactive_unavailable catch_model
    catch_scope write_names write_source.
Definition write_program :=
  suite_stack checked_stack catch_scope unused_managers id catch_table
    inactive_unavailable catch_model write_code.
