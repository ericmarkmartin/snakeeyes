From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame ExpressionLower ExpressionTyping ExpressionBoundary ExpressionOperandFrame
  CallAgreement GetattrGuard GetattrModel GetattrCases GetattrTyping GetattrSafety GetattrNested
  SavedGlobalModel SavedGlobalProgram SavedGlobalSupport.

Import AttrSite AttrCaller AttrNested.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation typed m post := (expression_typed m target_table (body_inputs args) γ
    binding_heap (private_roots (global_extra γ)) post).

  (* Reuse the same expression proof under different saved operands
     and continuations. Neither the earlier callable nor a previous
     argument needs to be distinct from any result. *)
  Lemma typed_argument valid post stack tail w :
    match reply valid w with
    | Returned x => typed (api valid) post (ObjectValue x :: stack) tail EchoInstalled
    | Raised e => post (Raised e) EchoInstalled
    end ->
    typed (api valid) post stack (code ++ tail) w.
  Proof.
    intros Hnext.
    eapply subexpression_frame with (layout := frame_layout target_table locals)
      (e := request); first done.
    - exact (attr_typed γ valid w).
    - intros r t [-> ->]. by destruct (reply valid w).
  Qed.

  Lemma outer_reply valid w x :
    reply valid w = Returned x ->
    effect_at (invoke valid (selected_target w) [x;name valid])
      EchoInstalled (Returned x) EchoInstalled.
  Proof.
    destruct valid,w; cbn [reply]; try discriminate; intros [= <-].
    - exact (trigger_at EchoInstalled).
    - by intros.
    - by intros.
  Qed.

  Lemma nested_typed valid w :
    typed (fast valid) (attr_result (reply valid w)) [] ops w.
  Proof.
    apply (call_typed_iff (api valid) (Getattr.dispatch binding_strings known (api valid))
      (agrees valid)).
    apply type_target. apply typed_argument.
    destruct (reply valid w) as [x|e] eqn:Hanswer; last done.
    apply typed_argument. eapply type_rebound.
    - exact (lift_value_at ObjectValue _ _ _ _ (outer_reply valid w x Hanswer)).
    - destruct valid,w; cbn [reply] in Hanswer; try discriminate; injection Hanswer as <-.
      + constructor; [by exists global_receiver|done].
      + constructor; [by exists (global_plain [])|done].
      + constructor; [by exists global_receiver|done].
    - by constructor.
  Qed.
End Typing.

Theorem nested_getattr_safe valid w :
  attr_safe (fast valid) (body_inputs args) ops w (reply valid w).
Proof.
  apply attr_graph_safe; last by intros; apply nested_typed.
  constructor; first by exists (global_plain []).
  constructor; first by exists global_receiver.
  constructor; [by exists (global_plain [4;11])|done].
Qed.
