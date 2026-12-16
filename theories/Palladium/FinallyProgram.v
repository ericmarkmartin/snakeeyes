From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionCalls
  GetterHeap ManagerMethod StatementSlots StatementFinally Statements StatementCheck
  StatementRuns StatementGraph ShadowProgram RescueProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* All three clients protect the same suite. Each cleanup reads the
   updated frame and can run another call, even after a failed exit.

     finally: retry(x)
     finally: return retry(echo)
     finally:
         try: return retry(x)
         except: return echo(x)
*)
Inductive finally_form := DiscardAnswer | ReturnInstead | RecoverAgain.
Definition final_identity form :=
  match form with DiscardAnswer => 24 | ReturnInstead => 25 | RecoverAgain => 26 end.
Definition final_clause form : Stmt.clause string (Stmt.statement string) :=
  match form with
  | DiscardAnswer => Stmt.Run (Expr.Call (Expr.Local "retry") [Expr.Local "x"])
  | ReturnInstead => Stmt.Exit (Stmt.End (return_call "retry" "echo"))
  | RecoverAgain => Stmt.Exit (Stmt.Attempt rescue_handler shadow_echo)
  end.
Definition final_source form := Stmt.Finally rescue_body (final_clause form).
Definition final_code form :=
  let retry := Stmt.Finish [ReadLocal 3;ReadLocal 1;InvokeObject 1] in
  Stmt.Ensure (Stmt.mode (final_clause form))
    (Stmt.Manage [ReadLocal 0] (Some 1)
      (Stmt.Finish [ReadLocal 3;ReadLocal 0;InvokeObject 1]) (Stmt.Finish [ReadLocal 0]))
    match form with
    | DiscardAnswer => retry
    | ReturnInstead => Stmt.Finish [ReadLocal 3;ReadLocal 2;InvokeObject 1]
    | RecoverAgain => Stmt.Handle retry (Stmt.Finish [ReadLocal 2;ReadLocal 1;InvokeObject 1])
    end.
Definition final_action form fails reject :=
  rescue_terms fails outer_scope (final_source form) (rescue_args reject).
Definition final_job form fails reject :=
  statement_stack (shadow_stack fails) outer_scope (shadow_config fails) id
    shadow_table (final_code form) (rescue_args reject).

Lemma checked_final form :
  check_parameters shadow_table rescue_names 4 (final_source form) = Some (final_code form).
Proof. by destruct form. Qed.
Lemma final_sites form : statement_sites (final_code form) = [].
Proof. by destruct form. Qed.

Definition last_value (fails : bool) w :=
  match w with
  | Installed false => 2
  | Installed true => 13
  | Replaced => if fails then 13 else 6
  end.
Definition prior_exit w : api_result nat nat :=
  match w with
  | Installed false => Returned 2
  | Installed true => Raised 11
  | Replaced => Raised 13
  end.
Lemma protected_slots_exit fails reject w :
  protected_result fails reject w = (rescue_slots reject (last_value fails w),prior_exit w).
Proof. by destruct w as [[]|]. Qed.

(* The callee sees the protected exception if there was one, and
   otherwise sees the enclosing handler. Its rejection can itself
   be handled by a nested except inside the cleanup. *)
Definition dynamic_retry (reject : bool) s x : api_result nat nat :=
  if reject then Raised (scoped_error s) else Returned x.
Definition final_argument form x :=
  match form with ReturnInstead => 8 | _ => x end.
Definition final_current form reject s x :=
  (rescue_slots reject x,
   match form with
   | RecoverAgain => Returned x
   | _ => dynamic_retry reject s (final_argument form x)
   end).
Definition final_result form fails reject w :=
  final_slots (Stmt.mode (final_clause form)) (prior_exit w)
    (final_current form reject (exit_stack outer_scope (prior_exit w)) (last_value fails w)).
