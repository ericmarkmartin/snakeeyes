From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  NativeStack NativeStackRuns CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  ExpressionIdentity FrameSteps FrameStackRuns StackProgram ExpressionExact FrameExact
  SavedGlobalModel SavedGlobalProgram LateLookup LateDispatch.

Definition logged_target (mutable : bool) phase : api_result nat nat :=
  match phase with
  | EchoInstalled => Returned 2
  | _ => if mutable then Raised 7 else Returned 2
  end.
Definition logged_answer (allowed mutable : bool) phase : api_result nat nat :=
  if allowed then match phase with
    | PickAndRaise => Raised 7
    | _ => logged_target mutable phase end
  else Raised 7.
Definition logged_after (allowed : bool) phase n :=
  (if allowed then EchoInstalled else phase,S n).

Section Calls.
  Variable allowed mutable : bool.
  Local Notation api := (logged_api allowed).
  Local Notation m := (logged_calls allowed mutable).
  Local Notation actual := (replace_calls api (call m)).
  Local Notation python := (exact_python (logged_select mutable) api logged_bodies
    (callbacks (reject_call 7))).

  Lemma switch_at phase n :
    effect_at (call m 3 [2]) (phase,n) (switch_answer phase) (EchoInstalled,n).
  Proof.
    apply (python SwitchLogged); [done|by eexists; reflexivity|].
    eapply exact_get with (x := 2) (name := 13).
    - apply exact_local. done.
    - apply (exact_literal _ _ _ _ _ trigger_key). done.
    - apply logged_trigger.
  Qed.

  (* After the descriptor changes the binding, the old callable
     may still enter the identity frame. If it delegates instead,
     Relay invokes object 2 with no arguments, reaching the fallback. *)
  Lemma captured_invocation phase n :
    effect_at (call m (selected_target phase) [2]) (EchoInstalled,n)
      (logged_target mutable phase) (EchoInstalled,n).
  Proof.
    intros r u.
    have Hsaved : call m 5 [2] (EchoInstalled,n) r u <->
      r = (if mutable then Raised 7 else Returned 2) ∧ u = (EchoInstalled,n).
    { destruct mutable.
      - rewrite (call_selected (logged_calls allowed true) 5 [2] (EchoInstalled,n)
          (NativeEntry Relay) eq_refl) native_relay_run.
        rewrite (call_selected (logged_calls allowed true) 2 [] (EchoInstalled,n)
          OtherEntry eq_refl) native_external_run. done.
      - rewrite (call_selected (logged_calls allowed false) 5 [2] (EchoInstalled,n)
          (PythonFrame IdentityLogged) eq_refl) executed_python.
        apply identity_execution. }
    destruct phase; [exact Hsaved|exact Hsaved|].
    rewrite (call_selected m 8 [2] (EchoInstalled,n) (NativeEntry Echo) eq_refl).
    apply native_echo_run.
  Qed.

  Lemma argument_at phase n :
    expression_at actual target_table (body_locals (logged_bodies RunLogged) logged_args)
      switch_call (phase,n) (tagged_exit ObjectValue (switch_answer phase)) (EchoInstalled,n).
  Proof.
    eapply exact_call with (f := 3) (xs := [2]).
    - apply exact_local. done.
    - eapply exact_cons; [apply exact_local; done|apply exact_no_args].
    - apply switch_at.
  Qed.

  Theorem logged_at_entry phase n :
    effect_at (call m 10 logged_args) (phase,n) (logged_answer allowed mutable phase)
      (logged_after allowed phase n).
  Proof.
    apply (python RunLogged); [done|by eexists; reflexivity|].
    pose proof (exact_global actual target_table (body_locals (logged_bodies RunLogged)
      logged_args) 0 12 target_key (phase,n) _ _ eq_refl (logged_at allowed phase n)) as Hget.
    have Harg := argument_at phase (S n).
    have Hinvoke := captured_invocation phase (S n).
    destruct allowed.
    - destruct phase.
      + eapply exact_call with (xs := [2]); [exact Hget| |exact Hinvoke].
        eapply exact_cons; [exact Harg|apply exact_no_args].
      + eapply argument_error; [exact Hget|by apply first_error].
      + eapply exact_call with (xs := [2]); [exact Hget| |exact Hinvoke].
        eapply exact_cons; [exact Harg|apply exact_no_args].
    - by apply callee_error.
  Qed.

  Theorem late_at_entry phase n :
    effect_at (call (late_calls allowed mutable) 10 logged_args)
      (phase,n) (logged_answer allowed mutable phase) (logged_after allowed phase n).
  Proof. intros r u. rewrite late_equivalent. apply logged_at_entry. Qed.
End Calls.
