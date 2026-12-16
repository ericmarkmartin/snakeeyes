From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame
  FrameControl FrameSteps ExpressionExact FrameExact ReturnInvoke GetterHeap ManagerMethod.

(* The Python source is the same for every implementation of Echo.
   Retain every result, exception and private state of the nested call. *)
Section Frames.
  Context {W Native C K : Type}.
  Variable choose : nat -> list nat -> W -> destination manager_frame Native.
  Variable api : expression_runtime W nat.
  Variable native : participant W nat nat (option Native) C K.
  Local Notation p := (mixed choose (frame_participant api manager_bodies) native).
  Local Notation m := (stack_semantics p).

  Lemma value_method w r u :
    choose 3 [] w = PythonFrame GetValue ->
    effect_at (lookup_field api 2 6) w r u ->
    effect_at (call m 3 []) w r u.
  Proof.
    intros Hsel Hget out after.
    apply (exact_python choose api manager_bodies native GetValue);
      [done|by eexists; reflexivity|].
    eapply exact_get with (x := 2) (name := 6).
    - by apply exact_constant.
    - by apply (exact_literal _ _ _ _ _ read_key).
    - done.
  Qed.

  Lemma saved_method cls obj tb w :
    choose 5 [cls;obj;tb] w = PythonFrame UseException ->
    ∀ out u, call m 5 [cls;obj;tb] w out u <-> call m 8 [obj] w out u.
  Proof.
    intros Hsel.
    eapply (python_invoke choose api manager_bodies native UseException) with (mid := w);
      [done|by eexists; reflexivity|reflexivity| |].
    - by apply exact_constant.
    - eapply exact_cons; [apply exact_local; done|apply exact_no_args].
  Qed.
End Frames.
