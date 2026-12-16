From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Result Effects ExceptionStack
  ContextManager Interop CallExecution.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine ExpressionFrame
  FrameSteps Phases ManagerStack StatementSlots StatementFinally Statements StatementCheck
  StatementRuns StatementGraph DirectManagers HandledRead HandledProgram.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The cleanup either invokes inspect_current for its effects or
   returns its result. The handler never names the exception.

   def observe(work, inspect_current, reader, cleanup):
       try:
           try: return work()
           except: return inspect_current(reader)
       finally:
           [return] inspect_current(cleanup)
*)
Definition observed_names := ["work";"inspect_current";"reader";"cleanup"].
Definition observed_locals work reader cleanup := [work;53;reader;cleanup].
Definition observed_identity (replace : bool) := if replace then 57 else 58.
Definition observed_pool : pools nat := Pools [] [].
Definition query_reader name :=
  Expr.Call (Expr.Local "inspect_current") [Expr.Local name].
Definition observed_work :=
  Stmt.End (Expr.Return (Expr.Call (Expr.Local "work") [])).
Definition observed_attempt :=
  Stmt.Attempt observed_work (Stmt.End (Expr.Return (query_reader "reader"))).
Definition observed_clause (replace : bool) :=
  if replace then Stmt.Exit (Stmt.End (Expr.Return (query_reader "cleanup")))
  else Stmt.Run (query_reader "cleanup").
Definition observed_source replace := Stmt.Finally observed_attempt (observed_clause replace).
Definition observed_code replace :=
  Stmt.Ensure (Stmt.mode (observed_clause replace))
    (Stmt.Handle (Stmt.Finish [ReadLocal 0;InvokeObject 0])
      (Stmt.Finish [ReadLocal 1;ReadLocal 2;InvokeObject 1]))
    (Stmt.Finish [ReadLocal 1;ReadLocal 3;InvokeObject 1]).

Lemma observed_checked replace :
  check_parameters observed_pool observed_names 4 (observed_source replace) =
    Some (observed_code replace).
Proof. by destruct replace. Qed.

Lemma observed_sites replace : statement_sites (observed_code replace) = [].
Proof. by destruct replace. Qed.

Definition recovered_read t work reader :=
  match inspect_answer work t with
  | Returned x => Returned x
  | Raised e => inspect_answer reader (push_frame (Some e) t)
  end.

Definition observed_result replace t work reader cleanup :=
  let previous := recovered_read t work reader in
  let final := inspect_answer cleanup (exit_stack t previous) in
  final_slots (Stmt.mode (observed_clause replace)) previous
    (observed_locals work reader cleanup,final).

Section Run.
  Context {W : Type}.
  Variable reader : scope_reader W.
  Definition read_stack s := inspect_selected s reader.
  Definition read_effective s := replace_calls inspect_api (call (stack_semantics (read_stack s))).
  Definition read_config := declining_managers (λ _ : W,inspect_heap) 12 16 (λ _ _,16).
  Definition read_models s := stack_context read_stack s read_config.
  Definition read_terms s := evaluate_statement read_effective read_models observed_pool s observed_names.
  Definition read_job s replace := statement_stack read_stack s read_config id observed_pool
    (observed_code replace).
End Run.
