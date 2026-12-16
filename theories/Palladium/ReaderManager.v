From Stdlib Require Import String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects CheckGraph Result Effects ExceptionStack
  Attributes MethodTruth ContextManager Interop CallExecution Participants.
From SnakeEyes.Palladium Require Import Language Expression ExpressionMachine ExpressionFrame
  FrameControl FrameSteps FrameChecked ManagerStack JobFrame StatementSlots Statements
  StatementCheck StatementRuns StatementGraph DirectManagers SavedGlobalModel HandledProgram.

Local Open Scope nat_scope.
Local Open Scope string_scope.

(* The class stores two callable objects without descriptor hooks.
   Both call the exception reader. Entry takes zero arguments. Exit
   takes the class, value and traceback supplied by the manager.

   def probe(manager, work, seen):
       with manager as seen:
           return work()
       return seen
*)
Definition probe_names := ["manager";"work";"seen"].
Definition probe_table : pools nat := Pools [] [].
Definition probe_inputs work old := [60;work;old].
Definition probe_source :=
  Stmt.With (Expr.Local "manager") "seen"
    (Stmt.End (Expr.Return (Expr.Call (Expr.Local "work") [])))
    (Stmt.End (Expr.Return (Expr.Local "seen"))).
Definition probe_ops :=
  Stmt.Manage [ReadLocal 0] (Some 2)
    (Stmt.Finish [ReadLocal 2; InvokeObject 0]) (Stmt.Finish [ReadLocal 0]).

Lemma probe_checked : check_parameters probe_table probe_names 3 probe_source = Some probe_ops.
Proof. done. Qed.
Lemma probe_sites : statement_sites probe_ops = [].
Proof. done. Qed.

Definition probe_class :=
  put_attribute (put_attribute global_meta (method_name EnterMethod) 62)
    (method_name ExitMethod) 64.
Definition marker_record := ObjectRecord 70 Ordinary ∅ [].

(* Closure 68 captures the code, manager, throwing work item
   and previous local. Object 13 has a class-level bool method.
   Its implementation can be supplied or linked as a Python frame. *)
Definition probe_heap :=
  <[13 := Some marker_record]>
  (<[70 := Some (put_attribute global_meta bool_name 71)]>
  (<[71 := Some (global_plain [72])]>
  (<[72 := Some (global_plain [73;52])]>
  (<[73 := Some (global_plain [74])]>
  (<[74 := Some (global_plain [57;58;56])]>
  (<[68 := Some (global_plain (66 :: probe_inputs 56 13))]>
  (<[69 := Some (global_plain [])]>
  (<[60 := Some (ObjectRecord 61 Ordinary ∅ [])]>
  (<[61 := Some probe_class]>
  (<[62 := Some (global_plain [63])]>
  (<[63 := Some (global_plain [52])]>
  (<[64 := Some (global_plain [65])]>
  (<[65 := Some (global_plain [52])]>
  (<[66 := Some (global_plain [])]> inspect_heap)))))))))))))).
Lemma probe_closed : heap_closed probe_heap.
Proof. apply check_closed_exact. by vm_compute. Qed.

Lemma live_marker : live probe_heap 13.
Proof. by exists marker_record. Qed.

Inductive probe_frame := ProbeEntry | ProbeExit.
Definition probe_methods k : expression_body string nat :=
  let pool := Pools [52] [] in
  let body := Expr.Return (Expr.Call (Expr.Constant 0) []) in
  match k with
  | ProbeEntry => Body 63 [] pool body
  | ProbeExit => Body 65 ["cls";"value";"tb"] pool body
  end.

Definition probe_route {W} (t : handler_stack nat) (f : nat) (xs : list nat) (_ : W) : destination probe_frame (handler_stack nat) :=
  if bool_decide (f = 62 ∧ xs = []) then PythonFrame ProbeEntry else
  if bool_decide (f = 64 ∧ length xs = 3) then PythonFrame ProbeExit else
  if bool_decide (f = 52 ∧ xs = []) then NativeEntry t else OtherEntry.

Lemma probe_ready {W} t k f xs (w : W) :
  probe_route t f xs w = PythonFrame k ->
  check_frame (probe_methods k) (length xs) = true ∧
    Forall (live probe_heap) (body_roots (probe_methods k)).
Proof.
  intros Hsel. unfold probe_route in Hsel.
  case_bool_decide as Hentry.
  - injection Hsel as <-. destruct Hentry as [_ ->]. split; first done.
    apply check_roots_exact. by vm_compute.
  - case_bool_decide as Hexit; last by case_bool_decide.
    injection Hsel as <-. destruct Hexit as [_ ->]. split; first done.
    apply check_roots_exact. by vm_compute.
Qed.

(* The truth operation is a supplied service. Only the exception
   returned by the exit reader has this profile. *)
Inductive probe_truth := AcceptError | DeclineError | FailTruth.
Definition tested_error verdict : api_result bool nat :=
  match verdict with AcceptError => Returned true | DeclineError => Returned false | FailTruth => Raised 16 end.
Definition probe_config {W : Type} verdict : manager_services W nat unit :=
  ManagerServices (direct_attributes (λ _,probe_heap)) (λ _ _ _,16) 12 (λ _ _,16) (λ _ _,None)
    (λ e obj w r u, r = (if Nat.eqb obj e then tested_error verdict else Returned false) ∧ u = w).

Definition seen_exception t := default 12 (visible_handler t).
Definition work_answer t f := inspect_answer (if bool_decide (f = 62) then 52 else f) t.
Definition probe_answer verdict t f :=
  match work_answer t f with
  | Returned x => Returned x
  | Raised e => match tested_error verdict with
                | Returned true => Returned (seen_exception t)
                | Returned false => Raised e
                | Raised replacement => Raised replacement end
  end.
Definition probe_result verdict t f := (probe_inputs f (seen_exception t),probe_answer verdict t f).

Section Run.
  Context {W : Type}.
  Variable impl : scope_reader W.
  Definition probe_stack t :=
    mixed (probe_route t) (frame_participant inspect_api probe_methods)
      (job_participant (methods_by_key impl) id).
  Definition probe_effective t := replace_calls inspect_api (call (stack_semantics (probe_stack t))).
  Definition probe_model verdict t := stack_context probe_stack t (probe_config verdict).
  Definition probe_action verdict t :=
    evaluate_statement probe_effective (probe_model verdict) probe_table t probe_names probe_source.
  Definition probe_job verdict t :=
    statement_stack probe_stack t (probe_config verdict) id probe_table probe_ops.
End Run.
