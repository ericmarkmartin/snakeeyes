From Stdlib Require Import String PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples
  CallStack Participants CallExecution NativeStack.
From SnakeEyes.Palladium Require Import Expression ExpressionProduct ExpressionMachine
  FrameSteps StackProgram Flow FlowCheck FlowControl ParticipantSum TailService
  FallbackControl SavedGlobalModel GetterProgram HookStackGraph HookStackModel.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* The old __getattr__ echoes its name. The new one invokes the
   underlying generic getter on a missing name without reentering
   the hook, like object.__getattribute__(obj, "target"). *)
Definition backup_body (old : bool) :=
  let args := ["obj";"name"] in
  if old then Flow.Routine 28 args (Pools [8] [])
    (Flow.Finish (Expr.Return (Expr.Call (Expr.Constant 0) [Expr.Local "name"])))
  else Flow.Routine 30 args (Pools [26] target_names)
    (Flow.Finish (Expr.Return
      (Expr.Call (Expr.Constant 0) [Expr.Local "obj";Expr.NameLiteral 0]))).
Definition backup_code old := ExitRoute (if old
  then [LoadConstant 0;ReadLocal 1;InvokeObject 1]
  else [LoadConstant 0;ReadLocal 0;LoadNameLiteral 0;InvokeObject 2]).

Lemma checked_backup old : object_flow (backup_body old) 2 = Some (backup_code old).
Proof. by destruct old. Qed.

Definition routed_key := (access_frame + (bool + (unit + unit)))%type.
Definition plain_key : routed_key := inr (inr (inl tt)).
Definition hook_key : routed_key := inr (inr (inr tt)).
Definition select_read_key w raw :=
  match raw with
  | [x;_] => if routed_subject w x then hook_key else plain_key
  | _ => plain_key
  end.

Definition hook_dispatch f xs (w : hook_state) : destination routed_key callback :=
  match access_dispatch f xs w.1 with
  | PythonFrame (inl key) => PythonFrame (inl key)
  | PythonFrame (inr _) => PythonFrame (select_read_key w xs)
  | NativeEntry k => NativeEntry k
  | OtherEntry =>
    if Nat.eqb f 26 then PythonFrame plain_key
    else if ((Nat.eqb f 27 || Nat.eqb f 29) && Nat.eqb (length xs) 2)%bool
      then PythonFrame (inr (inl (Nat.eqb f 27)))
      else OtherEntry
  end.

Lemma hook_shape f xs w key :
  hook_dispatch f xs w = PythonFrame (inl key) -> length xs = access_arity key.
Proof.
  unfold hook_dispatch. destruct (access_dispatch f xs w.1) as [[k|[]]|z|] eqn:H.
  - intros [= <-]. by eapply access_arity_required.
  - destruct xs as [|x [|n [|y rest]]]; cbn [select_read_key]; try done; by destruct (routed_subject w x).
  - done.
  - by repeat case_match.
Qed.

Lemma backup_shape f xs w old :
  hook_dispatch f xs w = PythonFrame (inr (inl old)) -> length xs = 2.
Proof.
  unfold hook_dispatch. destruct (access_dispatch f xs w.1) as [[k|[]]|z|]; try done.
  - destruct xs as [|x [|n [|y rest]]]; cbn [select_read_key]; try done; by destruct (routed_subject w x).
  - destruct (Nat.eqb f 26), (Nat.eqb f 27 || Nat.eqb f 29)%bool; try done.
    cbn. destruct (Nat.eqb (length xs) 2) eqn:H; [by apply Nat.eqb_eq in H|done].
Qed.

Lemma hook_unary f xs w k :
  hook_dispatch f xs w = NativeEntry k -> ∃ x, xs = [x].
Proof.
  unfold hook_dispatch. destruct (access_dispatch f xs w.1) as [[key|[]]|z|] eqn:H; try done.
  - intros _. by eapply access_unary.
  - by repeat case_match.
Qed.

Definition routed_host {V} (api : expression_runtime V nat) plan choose matches release :=
  participant_sum (flow_participant api no_bits access_bodies)
    (participant_sum (flow_participant api no_bits backup_body)
      (participant_sum (tail_service (Label:=unit) plan)
        (fallback_service (L:=unit) choose matches release))).

Definition hooked_api := extend_expression nat access_api.
Definition hooked_frames := flow_participant hooked_api no_bits access_bodies.
Definition backups := flow_participant hooked_api no_bits backup_body.
Definition direct_reads := tail_service via_descriptor.
Definition hook_reads accept := fallback_service via_hooks (catches_hook accept) clear_hook.
Definition handlers accept := participant_sum direct_reads (hook_reads accept).
Definition delegated accept := participant_sum backups (handlers accept).
Definition hooked_host accept := participant_sum hooked_frames (delegated accept).
Definition hooked_native := callbacks (W:=hook_state) (reject_call 31).
Definition hooked_stack accept := mixed hook_dispatch (hooked_host accept) hooked_native.
Definition hooked_semantics accept := stack_semantics (hooked_stack accept).
Definition hooked_calls accept := call (hooked_semantics accept).
Definition hooked_effective accept := replace_calls hooked_api (hooked_calls accept).
