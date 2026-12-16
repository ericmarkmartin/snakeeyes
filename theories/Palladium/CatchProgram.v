From Stdlib Require Import String ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects ExceptionStack Attributes ContextManager
  Interop CallExecution NativeExamples NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionCalls
  ExpressionFrame FrameSteps ManagerStack StackFailure StatementSlots StatementRaise
  Statements StatementCheck CatchSource CatchStack CatchHeap.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* def select(fail, probe, first, second, echo, x):
       try: return fail(x)
       except probe(first): return echo(x)
       except echo(second): return echo(second)
   No guard runs on ordinary return. Otherwise the first guard may
   return a type, a tuple, an invalid target or raise itself. *)
Definition catch_names := ["fail";"probe";"first";"second";"echo";"x"].
Definition return_argument (fn x : string) := Stmt.End (return_call fn x).
Definition call_guard (f x : string) := Expr.Call (Expr.Local f) [Expr.Local x].
Definition second_arm :=
  Catch.When (call_guard "echo" "second") (return_argument "echo" "second") Catch.Unhandled.
Definition first_arm :=
  Catch.When (call_guard "probe" "first") (return_argument "echo" "x") second_arm.
Definition catch_source := Catch.Try (return_argument "fail" "x") first_arm.
Definition local_call op x := [ReadLocal op;ReadLocal x;InvokeObject 1].
Definition catch_code :=
  Catch.Compiled (Stmt.Finish (local_call 0 5))
    (Catch.Check (local_call 1 2) (Stmt.Finish (local_call 4 5))
      (Catch.Check (local_call 4 3) (Stmt.Finish (local_call 4 3)) Catch.Escape)).
Definition catch_table : pools nat := Pools [] [].
Definition catch_identity := 40.

Lemma catch_checked : check_try catch_table catch_names 6 catch_source = Some catch_code.
Proof. done. Qed.

(* A scalar-valued guard is rejected by the lowering check. A Python
   object with the wrong type is checked dynamically instead. *)
Example scalar_guard_rejected :
  check_try catch_table catch_names 6
    (Catch.Try (return_argument "fail" "x")
      (Catch.When (Expr.Scalar 1) (return_argument "echo" "x") second_arm)) = None.
Proof. done. Qed.

Inductive catch_case :=
  | BodySuccess | ExactHit | TupleHit | LaterHit | NoHit
  | InvalidMember | NestedMember | TargetFailure.

Definition body_fn c := match c with BodySuccess => 8 | _ => 14 end.
Definition probe_fn c := match c with TargetFailure => 14 | _ => 8 end.
Definition first_pattern c :=
  match c with
  | ExactHit | TargetFailure => 31
  | TupleHit => 34
  | LaterHit => 32
  | NoHit => 35
  | BodySuccess | InvalidMember => 36
  | NestedMember => 37
  end.
Definition next_pattern c := match c with NoHit => 32 | _ => 30 end.
Definition catch_args c := [body_fn c;probe_fn c;first_pattern c;next_pattern c;8;13].

(* This binding has no globals, attributes or manager operations on
   the checked paths. Echo is an abstract native entry, while other
   calls report the error associated with the current handler. *)
Definition catch_api : expression_runtime link_world nat :=
  ExpressionRuntime (λ _, impossible_effect) (λ _ _, impossible_effect)
    (λ _ _, impossible_effect) 100%Z (λ _,impossible_effect) (λ _,impossible_effect).
Definition no_frames (key : Empty_set) : expression_body string nat := match key with end.
Definition route_guard (f : nat) (xs : list nat) (_ : link_world) : destination Empty_set callback :=
  if bool_decide (f = 8 ∧ length xs = 1) then NativeEntry Echo else OtherEntry.
Definition checked_stack s := stack_with_error route_guard catch_api no_frames (call_failure s).
Definition checked_calls s := stack_semantics (checked_stack s).
Definition effective s := replace_calls catch_api (call (checked_calls s)).

Definition unused_attrs : attribute_model link_world nat unit nat := {|
  graph := catch_heap;
  ancestors := λ _ _,[];
  descriptor := λ _ _,DescriptorSlots None None;
  plain_name := λ _ _ _,None;
  invoke_get := λ _ _ _,impossible_effect;
  invoke_set := λ _ _ _ _,impossible_effect;
  no_field := λ _ _ _ _ _,False;
  change_field := λ _ _ _ _ _ _,False;
  drop_replaced := λ _ _ _,False;
  general_read := λ _ _ _ _ _,False;
  general_write := λ _ _ _ _ _ _,False
|}.
Definition unused_managers :=
  ManagerServices unused_attrs (λ _ _ _,16) 12 (λ _,error_type) (λ _ _,None)
    (λ _ _,succeed false).
Definition checked_context s := stack_context checked_stack s unused_managers.
Definition catch_scope : handler_stack nat := Handlers None [].
Definition caught := push_frame (Some 13) catch_scope.
Definition catch_action :=
  try_effect effective checked_context catch_table inactive_unavailable
    catch_model catch_scope catch_names catch_source.
Definition catch_job :=
  catch_stack checked_stack catch_scope unused_managers id catch_table inactive_unavailable
    catch_model catch_code.

Definition catch_answer c : api_result nat nat :=
  match c with
  | BodySuccess | ExactHit | TupleHit => Returned 13
  | LaterHit => Returned 30
  | NoHit => Raised 13
  | InvalidMember | NestedMember => Raised 16
  | TargetFailure => Raised 17
  end.
Definition catch_result c := (catch_args c,catch_answer c).
Definition catch_after c : link_world :=
  match c with
  | InvalidMember | NestedMember => (true,false)
  | TargetFailure => (false,true)
  | _ => unlinked
  end.
