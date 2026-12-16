From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples NativeStack
  Participants CallStack CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame FrameControl FrameSteps
  StackProgram StackRuns Invocation InvocationRuns InvocationEcho SavedGlobalModel LateLookup.

(* Callable 5 can choose an implementation based on the current
   namespace. When mutable is true, the argument's descriptor changes
   its dispatch from the identity frame to Relay. The fast path
   bypasses the identity frame only at a unary invocation. *)
Definition delegates (mutable : bool) (w : lookup_world) :=
  if mutable then match w.1 with EchoInstalled => true | _ => false end else false.
Definition logged_select mutable f xs w : destination lookup_frame callback :=
  if bool_decide (f = 10 ∧ xs = logged_args) then PythonFrame RunLogged else
  if bool_decide (f = 3 ∧ xs = [2]) then PythonFrame SwitchLogged else
  if bool_decide (f = 5 ∧ length xs = 1) then
    (if delegates mutable w then NativeEntry Relay else PythonFrame IdentityLogged) else
  if bool_decide (f = 8 ∧ length xs = 1) then NativeEntry Echo else OtherEntry.

Definition echo_guard mutable : invocation_guard lookup_world nat lookup_frame callback :=
  λ f xs w, if bool_decide (f = 5 ∧ length xs = 1 ∧ delegates mutable w = false)
    then Some (NativeEntry Echo) else None.
Definition late_select mutable := checked_dispatch (logged_select mutable) (echo_guard mutable).
Definition logged_program allowed mutable :=
  stack_program (logged_select mutable) (logged_api allowed) logged_bodies 7.
Definition late_program allowed mutable :=
  stack_program (late_select mutable) (logged_api allowed) logged_bodies 7.
Definition logged_calls allowed mutable := stack_semantics (logged_program allowed mutable).
Definition late_calls allowed mutable := stack_semantics (late_program allowed mutable).

Lemma one_input (xs : list nat) : length xs = 1 -> ∃ x, xs = [x].
Proof. destruct xs as [|x [|y xs]]; try done. by exists x. Qed.

Theorem logged_evidence allowed mutable calls :
  invocation_evidence (logged_select mutable) (echo_guard mutable)
    (frame_participant (logged_api allowed) logged_bodies) (callbacks (reject_call 7)) calls.
Proof.
  apply echo_evidence. intros f xs w key. rewrite /echo_guard.
  case_bool_decide as H; last done. destruct H as (-> & Hlen & Hdelegate).
  destruct (one_input _ Hlen) as [x ->]. intros [= <-].
  exists x, IdentityLogged, 6. by rewrite /logged_select Hdelegate.
Qed.

Lemma late_python mutable f xs w key :
  late_select mutable f xs w = PythonFrame key ->
    match key with
    | RunLogged => f = 10 ∧ xs = logged_args
    | SwitchLogged => f = 3 ∧ xs = [2]
    | IdentityLogged => False
    end.
Proof.
  rewrite /late_select /checked_dispatch /echo_guard. case_bool_decide as Hg; first done.
  cbn [default]. rewrite /logged_select.
  case_bool_decide; first by intros [= <-].
  case_bool_decide; first by intros [= <-].
  case_bool_decide as Hfive.
  - destruct (delegates mutable w); first done. naive_solver.
  - by case_bool_decide.
Qed.

Lemma late_native mutable f xs w key :
  late_select mutable f xs w = NativeEntry key -> ∃ x, xs = [x].
Proof.
  rewrite /late_select /checked_dispatch /echo_guard. case_bool_decide as Hg.
  - intros _. by apply one_input, Hg.
  - cbn [default]. rewrite /logged_select. do 2 (case_bool_decide; first done).
    case_bool_decide as Hfive; first by intros _; apply one_input, Hfive.
    case_bool_decide as Height; [by intros _; apply one_input, Height|done].
Qed.

(* Includes arbitrary suspended callers, prior lookup effects, and
   exceptions at any depth, without an assumption about their origin. *)
Theorem late_exact allowed mutable q σ out after :
  stack_terminates (late_program allowed mutable) q σ out after <->
  stack_terminates (logged_program allowed mutable) q σ out after.
Proof. apply checked_executions; apply logged_evidence. Qed.

Theorem late_equivalent allowed mutable f xs w out after :
  call (late_calls allowed mutable) f xs w out after <->
  call (logged_calls allowed mutable) f xs w out after.
Proof. apply checked_exact; apply logged_evidence. Qed.
