From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length Integral Boxing CodeNames.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects ExpressionSequence.

Definition global_unary {Name} i (operand : Expr.expression Name) :=
  Expr.Return (Expr.Call (Expr.Global i) [operand]).
Definition explicit_length {Name} (operand : Expr.expression Name) :=
  Expr.Return (Expr.BoxInteger (Expr.RawLength operand)).

Section Refinement.
  Context {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable ints : integral_model W Id Id.

  (* A fact about the captured callable, independent of its spelling.
     The argument can perform arbitrary callbacks before the call. *)
  Definition builtin_length f :=
    forall x w out after, call_object api f [x] w out after <->
      boxed_size ints (raw_length api) x w out after.

  Definition can_box_lengths :=
    forall x w n mid, raw_length api x w (Returned n) mid ->
      exists out after, box_length ints n mid out after.

  Hypothesis wrap : wrap_integer api = box_integer ints.

  Lemma enter_builtin_length f mode value w post fail :
    builtin_length f -> (mode = Required -> can_box_lengths) ->
    observe_effect mode (call_effect api (ObjectValue f) [value]) w post fail <->
    observe_effect mode (measure_effect api value) w
      (λ scalar mid, observe_effect mode (wrap_effect api scalar) mid post fail) fail.
  Proof.
    intros Hb Hen. destruct value as [x|z].
    - cbn [call_effect as_objects measure_effect]. simpl.
      rewrite !observe_lift.
      rewrite (observe_same _ _ _ _ _ _ (Hb x w)).
      unfold boxed_size. rewrite observe_chain.
      + apply observe_reachable. intros n mid _. rewrite /wrap_effect wrap.
        by rewrite observe_lift.
      + intros Hmode. apply (Hen Hmode).
    - cbn [call_effect as_objects measure_effect]. by rewrite !observe_impossible.
  Qed.

  Context `{EqDecision Name}.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Local Notation source := (evaluate_return api table locals).

  (* A failed lookup skips the argument. The successful lookup's world
     is the initial world for the argument. Later rebinding the global
     cannot change which callable the current call has captured. *)
  Theorem length_after_lookup i name key operand mode w post :
    name_at (name_literals table) i = Some (name,key) ->
    (forall f mid, resolve_global api name w (Returned f) mid -> builtin_length f) ->
    (mode = Required -> can_box_lengths) ->
    source mode (global_unary i operand) w post <->
    observe_effect mode (resolve_global api name) w
      (λ _ mid, source mode (explicit_length operand) mid post)
      (λ err, post (Raised err)).
  Proof.
    intros Hi Hbuiltin Hready.
    cbn [global_unary evaluate_return evaluate evaluate_all followed].
    rewrite (name_index _ _ _ _ Hi) /= /followed observe_success /= observe_lift.
    apply observe_reachable. intros f mid Hf.
    cbn [explicit_length evaluate_return evaluate followed].
    apply (evaluate_continues api table locals mode operand).
    intros value here. apply enter_builtin_length; [by eapply Hbuiltin|done].
  Qed.

  Corollary stable_length i name key operand mode w f post :
    name_at (name_literals table) i = Some (name,key) ->
    effect_at (resolve_global api name) w (Returned f) w ->
    builtin_length f -> (mode = Required -> can_box_lengths) ->
    source mode (global_unary i operand) w post <->
    source mode (explicit_length operand) w post.
  Proof.
    intros Hi Hlookup Hbuiltin Hready.
    rewrite (length_after_lookup _ _ _ _ _ _ _ Hi); last done.
    - by rewrite (observe_at _ _ _ _ _ _ _ Hlookup).
    - intros g mid Hget. by apply Hlookup in Hget as [[= ->] _].
  Qed.
End Refinement.

From iris.program_logic Require Import adequacy.
From SnakeEyes.Palladium Require Import ExpressionMachine ExpressionLower ExpressionRuns.

Section Compiled.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable ints : integral_model W Id Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Variable operand : Expr.expression Name.
  Variable index : nat.
  Variable name fn : Id.
  Variable key : Text.text.
  Variable w : W.
  Variable original optimized : list instruction.
  Hypothesis Hwrap : wrap_integer api = box_integer ints.
  Hypothesis Hindex : name_at (name_literals table) index = Some (name,key).
  Hypothesis Hlookup : effect_at (resolve_global api name) w (Returned fn) w.
  Hypothesis Hbuiltin : builtin_length api ints fn.
  Hypothesis Horiginal : lower_return (frame_layout table locals)
    (global_unary index operand) = Some original.
  Hypothesis Hoptimized : lower_return (frame_layout table locals)
    (explicit_length operand) = Some optimized.
  Local Notation lang := (expression_machine api table locals.*2).

  Theorem specialize_length_safe post :
    can_box_lengths api ints ->
    (adequate (Λ:=lang) NotStuck (Evaluating [] original) (w,None) post <->
     adequate (Λ:=lang) NotStuck (Evaluating [] optimized) (w,None) post).
  Proof.
    intros Hen. rewrite -(lower_return_safe _ _ _ _ _ Horiginal)
      -(lower_return_safe _ _ _ _ _ Hoptimized).
    by apply (stable_length api ints Hwrap table locals index name key operand Required w fn).
  Qed.

  Theorem specialize_length_results out final :
    (∃ k, nsteps (Λ:=lang) k ([Evaluating [] original],(w,None)) [] ([Complete out],final)) <->
    (∃ k, nsteps (Λ:=lang) k ([Evaluating [] optimized],(w,None)) [] ([Complete out],final)).
  Proof.
    rewrite -(lower_return_possible _ _ _ _ _ Horiginal)
      -(lower_return_possible _ _ _ _ _ Hoptimized).
    by apply (stable_length api ints Hwrap table locals index name key operand Possible w fn).
  Qed.
End Compiled.
