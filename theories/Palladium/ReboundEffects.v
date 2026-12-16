From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace ContextManager ExceptionStack
  Interop NativeExamples NativeStack NativeStackRuns CallExecution Participants.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionExact ExpressionFrame FrameControl
  FrameSteps FrameExact ReturnInvoke StackProgram ManagerSimple ManagerStack ManagerTrace
  CatchHeap CatchProgram ReboundProgram.

Local Open Scope nat_scope.

(* Neither helper assumes what calling Echo does. They reduce
   the two Python frames to one nested call each, preserving the
   actual argument and all public and private effects of that call. *)
Section Methods.
  Context {W Native C K : Type}.
  Variable choose : nat -> list nat -> W -> destination rebinding_frame Native.
  Variable api : expression_runtime W nat.
  Variable native : participant W nat nat (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api rebound_bodies) native).
  Local Notation m := (stack_semantics p).

  Lemma rebound_entry_method w :
    choose 44 [] w = PythonFrame Entry ->
    ∀ r u, call m 44 [] w r u <-> call m 8 [6] w r u.
  Proof.
    intros Hsel.
    eapply (python_invoke choose api rebound_bodies native Entry) with (mid:=w);
      [done|by eexists; reflexivity|reflexivity| |].
    - by apply exact_constant.
    - eapply exact_cons; [by apply exact_constant|apply exact_no_args].
  Qed.

  Lemma rebound_exit_method cls obj tb w :
    choose 46 [cls;obj;tb] w = PythonFrame Exit ->
    ∀ r u, call m 46 [cls;obj;tb] w r u <-> call m 8 [obj] w r u.
  Proof.
    intros Hsel.
    eapply (python_invoke choose api rebound_bodies native Exit) with (mid:=w);
      [done|by eexists; reflexivity|reflexivity| |].
    - by apply exact_constant.
    - eapply exact_cons; [by apply exact_local|apply exact_no_args].
  Qed.
End Methods.

Lemma rebound_echo x w : effect_at (call rebound_calls 8 [x]) w (Returned x) w.
Proof.
  intros r u. have Hsel : resolve rebound_calls 8 [x] w = NativeEntry Echo by done.
  rewrite (call_selected _ _ _ _ _ Hsel). apply native_echo_run.
Qed.
Lemma rebound_fail w : effect_at (call rebound_calls 14 [42]) w (Raised 13) w.
Proof.
  intros r u. have Hsel : resolve rebound_calls 14 [42] w = OtherEntry by done.
  rewrite (call_selected _ _ _ _ _ Hsel).
  apply (native_external_run rebound_route (frame_participant catch_api rebound_bodies)
    (reject_call 13)).
Qed.

Definition rebound_verdict (suppress : bool) : api_result (completion nat) nat :=
  if suppress then Returned Suppressed else Raised 13.

Section Manager.
  Variable suppress : bool.
  Local Notation config := (rebound_config suppress).
  Local Notation model := (rebound_model suppress caught).
  Local Notation native := (callbacks (W:=link_world) (reject_call 13)).

  Lemma rebound_direct : no_binding_needed config.
  Proof. by intros. Qed.

  Lemma rebound_captured w : effect_at (capture model 42) w (Returned (44,46)) w.
  Proof.
    have Hbind := direct_binding_exact config rebound_stack caught rebound_direct.
    apply (capture_at _ _ _ _ _ w w).
    - intros r t. by rewrite Hbind.
    - intros r t. by rewrite Hbind.
    - done.
  Qed.

  Lemma rebound_enter w :
    effect_at (enter_context model 42) w (Returned (46,6)) w.
  Proof.
    eapply (enter_success_at model 42 44 46 _ w); first apply rebound_captured.
    intros r t. change (call rebound_calls 44 [] w r t <-> r = Returned 6 ∧ t = w).
    rewrite (rebound_entry_method rebound_route catch_api native w eq_refl).
    apply rebound_echo.
  Qed.

  (* Regardless of the value in [err], exit receives the exception
     13 in its argument triple. A false verdict preserves that id. *)
  Lemma rebound_exit w :
    effect_at (leave_context model 46 (Raised 13)) w (rebound_verdict suppress) w.
  Proof.
    have Hcall : effect_at (invoke_exit model 46 (exit_args model w (@Raised nat nat 13)))
        w (Returned 13) w.
    { intros r t. transitivity (call rebound_calls 8 [13] w r t).
      - apply (rebound_exit_method rebound_route catch_api native 31 13 12 w eq_refl).
      - apply rebound_echo. }
    intros r t. rewrite (leaving_at model _ _ _ _ _ Hcall).
    change ((∃ v u, (v = Returned suppress ∧ u = w) ∧ r = resolve_exception 13 v ∧ t = u)
      <-> r = rebound_verdict suppress ∧ t = w).
    split; first by intros (v & u & [-> ->] & -> & ->); destruct suppress.
    intros [-> ->]. exists (Returned suppress),w. by destruct suppress.
  Qed.
End Manager.
