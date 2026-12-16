From Stdlib Require Import String ssreflect.
From stdpp Require Import list gmap.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects Attributes
  ExceptionStack ContextManager Interop NativeExamples CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionMachine FrameSteps
  StackProgram SavedGlobalModel ManagerStack StatementSlots Statements StatementFinally
  StatementCheck StatementRaise CatchDecision CatchSource CatchStack CatchHeap CatchProgram DirectManagers.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* def rebound(fail, kind, manager, echo):
       try: return fail(manager)
       except kind as err:
           try:
               with manager as err:
                   raise
               return echo(err)
           finally:
               echo(err)

   The local and the active exception coincide before entry. Once
   entry returns 6, bare raise still refers to the original 13. *)
Definition rebound_names := ["fail";"kind";"manager";"echo"].
Definition rebound_args := [14;31;42;8].
Definition rebound_guard := Expr.Local "kind".
Definition rebound_get := call_guard "echo" "err".
Definition rebound_with := Stmt.With (Expr.Local "manager") "err" Stmt.Raise
  (return_argument "echo" "err").
Definition rebound_handler := Stmt.Finally rebound_with (Stmt.Run rebound_get).
Definition rebound_arms := Catch.WhenAs rebound_guard "err" rebound_handler Catch.Unhandled.
Definition rebound_source := Catch.Try (return_argument "fail" "manager") rebound_arms.
Definition rebound_id := 48.
Definition rebound_code :=
  Catch.Compiled (Stmt.Finish (local_call 0 2))
    (Catch.CheckAs [ReadLocal 1]
      (Stmt.Ensure ResumeExit
        (Stmt.Manage [ReadLocal 3] (Some 0) Stmt.Propagate (Stmt.Finish (local_call 5 0)))
        (Stmt.Finish (local_call 4 0)))
      Catch.Escape).

Lemma rebound_checked :
  check_try catch_table rebound_names (length rebound_args) rebound_source = Some rebound_code.
Proof. done. Qed.

(* Two Python callables stored directly on the class. Their code
   objects keep the constants alive. Echo 8 returns its argument. *)
Definition rebound_class :=
  put_attribute (put_attribute global_meta (method_name EnterMethod) 44)
    (method_name ExitMethod) 46.
Definition rebound_heap w :=
  <[42 := Some (ObjectRecord 43 Ordinary ∅ [])]>
  (<[43 := Some rebound_class]>
  (<[44 := Some (global_plain [45])]>
  (<[45 := Some (global_plain [8;6])]>
  (<[46 := Some (global_plain [47])]>
  (<[47 := Some (global_plain [8])]>
  (<[48 := Some (global_plain [])]>
  (* A zero-argument callable closes over the four inputs. The
     additional native entry 50 only appears in the outer registry. *)
  (<[49 := Some (global_plain (48::rebound_args))]>
  (<[50 := Some (global_plain [])]> (catch_heap w))))))))).
Lemma rebound_closed w : heap_closed (rebound_heap w).
Proof. apply check_closed_exact. by destruct w as [[] []]; vm_compute. Qed.

Definition rebound_attrs := direct_attributes rebound_heap.

Definition rebound_config (suppress : bool) :=
  ManagerServices rebound_attrs (λ _ _ _,16) 12 (λ _,error_type) (λ _ _,None)
    (λ _ x,succeed (Nat.eqb x 13 && suppress)).
Definition rebound_policy s :=
  CatchPolicy (catch_view s) (λ _,is_error_class) (λ _ _,iff_refl _)
    (λ _ _,reserved_error 16).
Inductive rebinding_frame := Entry | Exit.
Definition rebound_bodies key : expression_body string nat :=
  match key with
  | Entry => Body 45 [] (Pools [8;6] [])
      (Expr.Return (Expr.Call (Expr.Constant 0) [Expr.Constant 1]))
  | Exit => Body 47 ["kind";"arg";"tb"] (Pools [8] [])
      (Expr.Return (Expr.Call (Expr.Constant 0) [Expr.Local "arg"]))
  end.
Definition rebound_route (f : nat) (xs : list nat) (_ : link_world)
    : destination rebinding_frame callback :=
  if bool_decide (f = 44 ∧ xs = []) then PythonFrame Entry else
  if bool_decide (f = 46 ∧ length xs = 3) then PythonFrame Exit else
  if bool_decide (f = 8 ∧ length xs = 1) then NativeEntry Echo else OtherEntry.

Lemma rebound_python f xs w key :
  rebound_route f xs w = PythonFrame key ->
  match key with Entry => f = 44 ∧ xs = [] | Exit => f = 46 ∧ length xs = 3 end.
Proof. unfold rebound_route. repeat case_bool_decide; by intros [= <-]. Qed.
Lemma rebound_unary f xs w k :
  rebound_route f xs w = NativeEntry k -> ∃ x, xs = [x].
Proof.
  unfold rebound_route. repeat case_bool_decide; try discriminate.
  intros _. destruct xs as [|x [|y xs]]; simpl in *; eauto; naive_solver.
Qed.

Definition rebound_stack (_ : handler_stack nat) :=
  stack_program rebound_route catch_api rebound_bodies 13.
Definition rebound_calls := stack_semantics (rebound_stack catch_scope).
Definition rebound_api (_ : handler_stack nat) := replace_calls catch_api (call rebound_calls).
Definition rebound_model suppress t := stack_context rebound_stack t (rebound_config suppress).
Definition rebound_action suppress :=
  try_effect rebound_api (rebound_model suppress) catch_table inactive_unavailable
    rebound_policy catch_scope rebound_names rebound_source.
Definition rebound_job suppress :=
  catch_stack rebound_stack catch_scope (rebound_config suppress) id catch_table
    inactive_unavailable rebound_policy rebound_code rebound_args.
Definition rebound_answer (suppress : bool) : api_result nat nat :=
  if suppress then Returned 6 else Raised 13.
Definition rebound_result suppress := (rebound_args,rebound_answer suppress).
