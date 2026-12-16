From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  Participants NativeStack NativeStackRuns CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  FrameControl FrameSteps StackProgram ExpressionExact FrameExact ReturnInvoke
  SavedGlobalModel SavedGlobalProgram RelayBinding.

Section Frames.
  Context {W Native C K : Type}.
  Variable choose : nat -> list nat -> W -> destination relay_frame Native.
  Variable api : expression_runtime W nat.
  Variable native : participant W nat nat (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api relay_bodies) native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).

  (* Preserve all private outcomes of the invoked entry. These reductions
     also work for a foreign participant that carries a memory component. *)
  Lemma resolved_relay x w f u :
    choose 10 [x] w = PythonFrame RelayOuter ->
    effect_at (resolve_global api 12) w (Returned f) u ->
    ∀ out after, call m 10 [x] w out after <-> call m f [x] u out after.
  Proof.
    intros Hsel Hread.
    eapply (python_invoke choose api relay_bodies native RelayOuter) with (mid := u);
      [done|by eexists; reflexivity|reflexivity| |].
    - apply (exact_global actual _ _ 0 12 target_key w (Returned f) u); done.
    - eapply exact_cons; [apply exact_local; done|apply exact_no_args].
  Qed.

  Lemma triggered_relay w r u :
    choose 3 [] w = PythonFrame RelayThunk ->
    effect_at (lookup_field api 2 13) w r u ->
    ∀ out after, call m 3 [] w out after <->
      match r with
      | Returned y => call m 8 [y] u out after
      | Raised e => out = Raised e ∧ after = u
      end.
  Proof.
    intros Hsel Hget.
    have Harg : expression_at actual relay_table [] relay_read w
        (tagged_exit ObjectValue r) u.
    { eapply exact_get with (x := 2) (name := 13).
      - apply exact_constant. done.
      - apply (exact_literal _ _ _ _ _ trigger_key). done.
      - done. }
    destruct r as [y|e].
    - eapply (python_invoke choose api relay_bodies native RelayThunk) with (mid := w);
        [done|by eexists; reflexivity|reflexivity| |].
      + by apply exact_constant.
      + eapply exact_cons; [exact Harg|apply exact_no_args].
    - apply (exact_python choose api relay_bodies native RelayThunk);
        [done|by eexists; reflexivity|].
      eapply argument_error; [apply exact_constant; reflexivity|].
      by apply first_error.
  Qed.
End Frames.

Definition relay_answer w : api_result nat nat :=
  match w with
  | PickInstalled => Returned 2
  | PickAndRaise => Raised 7
  | EchoInstalled => Returned 3
  end.

(* The first resolution can enter Relay. The next resolution observes
   Echo even when the suspended caller received an exception. *)
Theorem relay_effect w :
  effect_at (call relay_calls 10 [3]) w (relay_answer w) EchoInstalled.
Proof.
  intros out after.
  rewrite (resolved_relay relay_dispatch binding_api (callbacks (reject_call 7)) 3 w
    (selected_target w) w eq_refl (target_at w)).
  have Hecho : ∀ x, call relay_calls 8 [x] EchoInstalled out after <->
    out = Returned x ∧ after = EchoInstalled.
  { intros x. by rewrite (call_selected relay_calls 8 [x] EchoInstalled
      (NativeEntry Echo) eq_refl) native_echo_run. }
  have Hrelay : call relay_calls 5 [3] w out after <-> call relay_calls 3 [] w out after.
  { by rewrite (call_selected relay_calls 5 [3] w (NativeEntry Relay) eq_refl) native_relay_run. }
  have Hthunk := triggered_relay relay_dispatch binding_api (callbacks (reject_call 7)) w
    (switch_answer w) EchoInstalled eq_refl (trigger_at w) out after.
  destruct w; cbn [selected_target switch_answer relay_answer] in *.
  - by rewrite Hrelay Hthunk Hecho.
  - by rewrite Hrelay Hthunk.
  - apply Hecho.
Qed.
