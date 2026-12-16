From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionCalls
  GetterHeap ManagerMethod StatementSlots StatementFinally StatementRaise Statements
  StatementCheck StatementRuns StatementGraph ShadowProgram RescueProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The protected suite is unchanged. The retry can return the very
   exception it is handling, or raise another one.

     except:
         try: return retry(x)
         finally: raise

   The lexical handler guarantees an active exception in both cases.
   The innermost cleanup sees whichever exception is active then. *)
Definition reraise_tail := Stmt.Finally rescue_handler (Stmt.Exit Stmt.Raise).
Definition reraise_source := Stmt.Attempt rescue_body reraise_tail.
Definition reraise_code :=
  Stmt.Handle
    (Stmt.Manage [ReadLocal 0] (Some 1)
      (Stmt.Finish [ReadLocal 3;ReadLocal 0;InvokeObject 1]) (Stmt.Finish [ReadLocal 0]))
    (Stmt.Ensure OverrideExit (Stmt.Finish [ReadLocal 3;ReadLocal 1;InvokeObject 1])
      Stmt.Propagate).
Definition reraise_identity := 27.
Definition reraise_action fails reject :=
  rescue_terms fails outer_scope reraise_source (rescue_args reject).
Definition reraise_job fails reject :=
  statement_stack (shadow_stack fails) outer_scope (shadow_config fails) id
    shadow_table reraise_code (rescue_args reject).
Lemma checked_reraise :
  check_parameters shadow_table rescue_names 4 reraise_source = Some reraise_code.
Proof. done. Qed.
Lemma reraise_sites : statement_sites reraise_code = [].
Proof. done. Qed.

Definition retried_error (reject : bool) e :=
  if reject then scoped_error (push_frame (Some e) outer_scope) else e.
Definition reraise_result (fails reject : bool) w : local_result nat nat nat :=
  match w with
  | Installed false => (rescue_slots reject 2,Returned 2)
  | Installed true => (rescue_args reject,Raised (retried_error reject 11))
  | Replaced => (rescue_slots reject (if fails then 13 else 6),Raised (retried_error reject 13))
  end.

(* A second program starts either with two empty handler slots above
   an active exception, or with no current exception at all. A
   RuntimeError service is available on the latter path. *)
Definition bare_names := ["x";"echo"].
Definition bare_body := Stmt.Finally shadow_echo (Stmt.Exit Stmt.Raise).
Definition bare_body_code :=
  Stmt.Ensure OverrideExit (Stmt.Finish [ReadLocal 1;ReadLocal 0;InvokeObject 1]) Stmt.Propagate.
Definition bare_source (empty : bool) :=
  if empty then Stmt.Attempt Stmt.Raise bare_body else bare_body.
Definition bare_code (empty : bool) :=
  if empty then Stmt.Handle Stmt.Propagate bare_body_code else bare_body_code.
Definition bare_identity (empty : bool) := if empty then 28 else 29.
Definition bare_scope (empty : bool) :=
  if empty then Handlers None [] else Handlers None [None;Some 17].
Definition bare_error (empty : bool) := if empty then 16 else 17.
Definition bare_argument (empty : bool) := if empty then 6 else 17.
Definition bare_args empty := [bare_argument empty;8].
Definition bare_result empty : local_result nat nat nat := (bare_args empty,Raised (bare_error empty)).
Definition bare_service : inactive_service access_state nat := reserved_error 16.
Definition bare_action empty :=
  evaluate_statement_with (shadow_effective false) (shadow_models false) shadow_table
    bare_service (bare_scope empty) bare_names (bare_source empty) (bare_args empty).
Definition bare_job empty :=
  statement_stack_with (shadow_stack false) (bare_scope empty) (shadow_config false)
    id shadow_table bare_service (bare_code empty) (bare_args empty).
Lemma checked_bare empty :
  check_parameters shadow_table bare_names 2 (bare_source empty) = Some (bare_code empty).
Proof. by destruct empty. Qed.

(* A conservative check reports a service request outside a handler.
   At runtime a visible handler can also discharge that request. *)
Example bare_requests empty :
  statement_sites (bare_code empty) = [InactiveRaise] ∧ sites_under true (bare_code empty) = [].
Proof. by destruct empty. Qed.
Example bare_needs_service :
  ¬raise_ready inactive_unavailable (bare_scope true) Replaced.
Proof. rewrite unavailable_requires_handler. by intros [e H]. Qed.
