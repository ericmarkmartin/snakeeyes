From Stdlib Require Import String.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Objects Result Effects Integral Boxing Interop
  CallExecution Participants.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionEffects
  ExpressionSequence ExpressionMachine ExpressionLength ExpressionFrame FrameControl
  FrameSteps FrameStackRuns FrameResults FrameExpression FrameBoxing FrameMeasure.

Local Open Scope string_scope.

(* One implementation of the unary callable, after dispatch. Lookup,
   argument evaluation and the captured callable remain in its caller.
   The callee receives the actual argument as a borrowed object. *)
Definition boxed_length_body {Id} (code : Id) :=
  Body code ["obj"] (Pools [] []) (explicit_length (Expr.Local "obj")).

Lemma lower_boxed_length {Id} (code x : Id) :
  lower_frame (boxed_length_body code) [x] = Some [ReadLocal 0;MeasureLength;MakeInteger].
Proof. reflexivity. Qed.

Section Implementation.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable ints : integral_model W Id Id.
  Hypothesis Hwrap : wrap_integer api = box_integer ints.

  Lemma evaluate_boxed_length code x mode w post :
    (mode = Required -> can_box_lengths api ints) ->
    (evaluate_return api (body_pool (boxed_length_body code))
      (body_locals (boxed_length_body code) [x]) mode
      (body_statement (boxed_length_body code)) w post <->
     observe_effect mode (boxed_size ints (raw_length api) x) w
       (λ y, post (Returned (ObjectValue y))) (λ e, post (Raised e))).
  Proof.
    intros Hbox. cbn [boxed_length_body body_statement explicit_length evaluate_return
      evaluate followed].
    rewrite /= observe_success observe_lift /boxed_size observe_chain.
    - apply observe_reachable. intros n mid _. rewrite /wrap_effect Hwrap.
      exact (observe_lift ObjectValue _ mode mid _ _).
    - intros Hreq. apply (Hbox Hreq).
  Qed.

  Theorem boxed_length_execution code x w out after :
    frame_execution (boxed_length_body code) api [x] w out after <->
    boxed_size ints (raw_length api) x w out after.
  Proof.
    rewrite (frame_execution_source _ _ _ _ _ _ _ (lower_boxed_length code x))
      evaluate_boxed_length; last done.
    split.
    - intros ([v|e] & next & Hrun & Hpost); destruct out; simpl in Hpost;
        destruct Hpost as [Heq Hstate]; simplify_eq; done.
    - intros Hrun. exists out, after. split; first done. by destruct out.
  Qed.
End Implementation.

Section Source.
  Context {W : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable ints : integral_model W Id Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.

  Lemma boxed_length_ready code x w :
    wrap_integer api = box_integer ints ->
    scalar_contract γ heap extra api ->
    constructor_contract γ heap extra api ints ->
    live (heap w) code ->
    source_ready api γ heap extra (boxed_length_body code) [x] w.
  Proof.
    intros Hwrap Hsize Hmake Hcode. split; first by eexists; apply lower_boxed_length.
    split; first by constructor; [done|constructor].
    apply (open_boxed_length api _ _ _ _ _ Hsize ints Hwrap Hmake).
    eapply open_local with (v := ObjectValue x); first done.
    exists x. split; first done. split; last done. intros y after _. by exists y.
  Qed.
End Source.

Section Stack.
  Context {W Id Frame Native C K : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body string Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable ints : integral_model W Id Id.
  Local Notation p := (mixed choose (frame_participant api bodies) native).
  Local Notation actual := (replace_calls api (call (stack_semantics p))).

  (* A stable callable identity supplies the evidence for a direct
     rewrite. It may still produce a different result in each world.
     The global spelling need not keep referring to it. *)
  Theorem length_from_dispatch f key code :
    wrap_integer api = box_integer ints ->
    bodies key = boxed_length_body code ->
    (∀ x w, choose f [x] w = PythonFrame key) ->
    builtin_length actual ints f.
  Proof.
    intros Hwrap Hbody Hselect x w out after.
    change (call (stack_semantics p) f [x] w out after <->
      boxed_size ints (raw_length actual) x w out after).
    rewrite (call_selected (stack_semantics p) f [x] w _ (Hselect x w)) executed_python Hbody.
    by apply boxed_length_execution.
  Qed.
End Stack.
