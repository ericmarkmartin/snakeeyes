From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Interop NativeExamples NativeStack
  CallStack Participants CallExecution OpenExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionEval
  ExpressionEffects ExpressionExact ExpressionIdentity ExpressionForward ReturnInvoke
  FrameControl FrameSteps LocalFrame StackRuns Invocation InvocationEcho InvocationRuns.

Local Open Scope string_scope.

(* Two ordinary object-valued Python definitions. The argument of the
   relay is evaluated once. The nested call can mutate the world or
   return an alias, raise, or have no result. *)
Lemma forward_execution {W Id} (api : expression_runtime W Id) code x w out after :
  frame_execution (forward_body code) api [x] w out after <->
  call_object api x [] w out after.
Proof.
  rewrite (frame_execution_source _ _ _ _ _ _ _ (lower_forward code x)).
  pose (table := body_pool (forward_body code)).
  pose (locals := body_locals (forward_body code) [x]).
  pose proof (exact_local api table locals "g" (ObjectValue x) w eq_refl) as Hfn.
  cbn [body_statement forward_body].
  rewrite (return_invoke _ _ _ _ _ _ _ _ _ _ Hfn (exact_no_args _ _ _ w)).
  split.
  - intros ([v|e] & next & Hr & Hpost); destruct out; simpl in Hpost;
      destruct Hpost as [He Ht]; simplify_eq; done.
  - intros H. exists out,after. split; first done. by destruct out.
Qed.

Module PythonCallbacks.
  Definition policy (W Id : Type) := callback -> Id -> Id -> W -> bool.
  Definition none {W Id} : policy W Id := λ _ _ _ _,false.
  Definition all {W Id} : policy W Id := λ _ _ _ _,true.

  Section Entries.
    Context {W Id Frame : Type}.
    Variable choose : Id -> list Id -> W -> destination Frame callback.
    Variable bodies : Frame -> expression_body string Id.
    Variable code : callback -> Id.
    Variable enabled : policy W Id.

    Definition extend (key : Frame + callback) :=
      match key with
      | inl old => bodies old
      | inr Echo => identity_body (code Echo)
      | inr Relay => forward_body (code Relay)
      end.

    Definition widen f xs w : destination (Frame + callback) callback :=
      match choose f xs w with
      | PythonFrame key => PythonFrame (inl key)
      | NativeEntry tag => NativeEntry tag
      | OtherEntry => OtherEntry
      end.

    Definition test : invocation_guard W Id (Frame + callback) callback :=
      λ f xs w, match choose f xs w, xs with
      | NativeEntry tag,[x] =>
          if enabled tag f x w then Some (PythonFrame (inr tag)) else None
      | _,_ => None
      end.
    Definition select := checked_dispatch widen test.

    Lemma hit f xs w key :
      test f xs w = Some key ->
      ∃ tag x, xs = [x] ∧ choose f xs w = NativeEntry tag ∧
        enabled tag f x w = true ∧ key = PythonFrame (inr tag).
    Proof.
      unfold test. destruct (choose f xs w) as [k|tag|]; try discriminate.
      destruct xs as [|x [|y more]]; try discriminate.
      destruct (enabled tag f x w) eqn:H; last done. intros [= <-]. by exists tag,x.
    Qed.

    Lemma redirected tag f x w :
      choose f [x] w = NativeEntry tag ->
      select f [x] w = if enabled tag f x w then PythonFrame (inr tag) else NativeEntry tag.
    Proof. intros H. unfold select, checked_dispatch, test, widen. rewrite H.
      by destruct (enabled tag f x w).
    Qed.

    Lemma preserved f xs w key :
      choose f xs w = PythonFrame key -> select f xs w = PythonFrame (inl key).
    Proof. intros H. by unfold select, checked_dispatch, test, widen; rewrite H. Qed.

    Lemma unregistered f xs w :
      choose f xs w = OtherEntry -> select f xs w = OtherEntry.
    Proof. intros H. by unfold select, checked_dispatch, test, widen; rewrite H. Qed.

    Lemma existing f xs w key :
      select f xs w = PythonFrame (inl key) -> choose f xs w = PythonFrame key.
    Proof.
      unfold select, checked_dispatch, widen.
      destruct (test f xs w) as [target|] eqn:Htest.
      - apply hit in Htest as (tag & x & _ & _ & _ & ->). done.
      - destruct (choose f xs w); try done. by intros [= <-].
    Qed.

    Lemma inserted f xs w tag :
      select f xs w = PythonFrame (inr tag) <->
        ∃ x, xs = [x] ∧ choose f xs w = NativeEntry tag ∧ enabled tag f x w = true.
    Proof.
      split.
      - unfold select, checked_dispatch, widen.
        destruct (test f xs w) as [target|] eqn:Htest.
        + apply hit in Htest as (c & x & -> & Hsel & H & ->).
          intros [= <-]. by exists x.
        + by destruct (choose f xs w).
      - intros (x & -> & Hsel & Hen). apply invocation_hit. by unfold test; rewrite Hsel Hen.
    Qed.

    Lemma kept_native f xs w tag :
      select f xs w = NativeEntry tag -> choose f xs w = NativeEntry tag.
    Proof.
      unfold select, checked_dispatch, widen.
      destruct (test f xs w) as [target|] eqn:Htest.
      - apply hit in Htest as (c & x & _ & _ & _ & ->). done.
      - destruct (choose f xs w); try done. by intros [= <-].
    Qed.
  End Entries.

  Section Calls.
    Context {W Id Frame : Type}.
    Variable choose : Id -> list Id -> W -> destination Frame callback.
    Variable api : expression_runtime W Id.
    Variable bodies : Frame -> expression_body string Id.
    Variable fallback : positional W Id Id.
    Variable code : callback -> Id.
    Variable enabled : policy W Id.
    Local Notation host := (frame_participant api bodies).
    Local Notation visitor := (frame_participant api (extend bodies code)).
    Local Notation native := (callbacks fallback).
    Local Notation base := (mixed choose host native).
    Local Notation widened := (mixed (widen choose) visitor native).
    Definition program := mixed (select choose enabled) visitor native.

    Lemma widened_dispatch calls f xs w out t :
      local_dispatch (widen choose) visitor native calls f xs w out t <->
      local_dispatch choose host native calls f xs w out t.
    Proof.
      unfold local_dispatch, widen. destruct (choose f xs w); try done.
      rewrite /local_body /=. rewrite !local_python. done.
    Qed.

    Lemma widened_calls f xs w r u :
      call (stack_semantics widened) f xs w r u <->
      call (stack_semantics base) f xs w r u.
    Proof.
      split.
      - refine (call_induction (widen choose) visitor native
          (call (stack_semantics base)) _ f xs w r u).
        intros. apply completed_fixpoint. by apply widened_dispatch.
      - refine (call_induction choose host native (call (stack_semantics widened)) _ f xs w r u).
        intros. apply completed_fixpoint. by apply widened_dispatch.
    Qed.

    Lemma evidence calls :
      invocation_evidence (widen choose) (test choose enabled) visitor native calls.
    Proof.
      intros f xs w key H out t. apply hit in H as (tag & x & -> & Hsel & _ & ->).
      unfold widen. rewrite Hsel invoke_frame. destruct tag.
      - rewrite invoke_echo. apply identity_execution.
      - rewrite invoke_relay. apply forward_execution.
    Qed.

    (* The hypothesis required for nested calls is discharged in
       both directions. There is no bound on recursive depth. *)
    Theorem equivalent f xs w r u :
      call (stack_semantics program) f xs w r u <->
      call (stack_semantics base) f xs w r u.
    Proof.
      rewrite -widened_calls. apply checked_exact; apply evidence.
    Qed.

    Lemma ongoing q σ r t :
      stack_terminates program q σ r t <-> stack_terminates widened q σ r t.
    Proof. apply checked_executions; apply evidence. Qed.
  End Calls.
End PythonCallbacks.
