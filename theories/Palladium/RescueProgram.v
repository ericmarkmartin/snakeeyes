From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionCalls
  GetterHeap ManagerMethod StatementSlots Statements StatementCheck StatementRuns
  StatementGraph ShadowProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* def rescue(manager, x, echo, retry):
       try:
           with manager as x:
               return echo(x)
           return x
       except:
           return retry(x)
*)
Definition rescue_names := ["manager";"x";"echo";"retry"].
Definition rescue_body :=
  Stmt.With (Expr.Local "manager") "x" shadow_echo (Stmt.End (Expr.Return (Expr.Local "x"))).
Definition rescue_handler := Stmt.End (return_call "retry" "x").
Definition rescue_source := Stmt.Attempt rescue_body rescue_handler.
Definition rescue_code :=
  Stmt.Handle
    (Stmt.Manage [ReadLocal 0] (Some 1)
      (Stmt.Finish [ReadLocal 3;ReadLocal 0;InvokeObject 1]) (Stmt.Finish [ReadLocal 0]))
    (Stmt.Finish [ReadLocal 3;ReadLocal 1;InvokeObject 1]).
Definition rescue_identity := 23.
Definition rescue_callee (reject : bool) := if reject then 14 else 8.
Definition rescue_slots reject x := [2;x;8;rescue_callee reject].
Definition rescue_terms fails s :=
  evaluate_statement (shadow_effective fails) (shadow_models fails) shadow_table
    s rescue_names.
Definition rescue_args reject := rescue_slots reject 13.
Definition rescue_action fails reject := rescue_terms fails outer_scope rescue_source
  (rescue_args reject).
Definition rescue_job fails reject :=
  statement_stack (shadow_stack fails) outer_scope (shadow_config fails) id
    shadow_table rescue_code (rescue_args reject).

Lemma checked_rescue :
  check_parameters shadow_table rescue_names 4 rescue_source = Some rescue_code.
Proof. done. Qed.
Lemma rescue_sites : statement_sites rescue_code = [].
Proof. done. Qed.

(* The protected suite may return normally, or fail before or after
   assigning x. A successful callback returns x, even when x is the
   caught error. The other callee raises according to the visible
   handled exception, with no pending indicator on entry. *)
Definition protected_result (fails reject : bool) w : local_result nat nat nat :=
  match w with
  | Installed false => (rescue_slots reject 2, Returned 2)
  | Installed true => (rescue_args reject, Raised 11)
  | Replaced => (rescue_slots reject (if fails then 13 else 6), Raised 13)
  end.
Definition retry_reply (reject : bool) e x : api_result nat nat :=
  if reject then Raised (scoped_error (push_frame (Some e) outer_scope)) else Returned x.
Definition rescue_result (fails reject : bool) w : local_result nat nat nat :=
  match w with
  | Installed false => (rescue_slots reject 2, Returned 2)
  | Installed true => (rescue_args reject, retry_reply reject 11 13)
  | Replaced =>
      let x := if fails then 13 else 6 in
      (rescue_slots reject x, retry_reply reject 13 x)
  end.
