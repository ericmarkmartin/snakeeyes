From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionSequence NormalizeState Flow Conditional ConditionalPlan
  ConditionalSlots.

(* Treat a registered service like any other call. The implementation
   chooses its two Boolean objects. A Python name spelling "bool" is
   not a certificate for this binding. *)
Definition supplies_truth {W Id} (api : expression_runtime W Id)
    (truth : Id -> effect W bool Id) (boolean : Id -> option bool) table slot :=
  ∃ f (tag : bool -> Id), constants table !! slot = Some f ∧
    (∀ bit, boolean (tag bit) = Some bit) ∧
    ∀ x w r u, call_object api f [x] w r u <->
      chain (truth x) (λ b, succeed (tag b)) w r u.

Section Service.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable truth : Id -> effect W bool Id.
  Variable boolean : Id -> option bool.
  Variable table : pools Id.
  Variable slot : nat.
  Variable mode : observation.
  Hypothesis installed : supplies_truth api truth boolean table slot.
  Local Notation env := (workspace Name (datum Id)).
  Local Notation implements := (implements_generator (Name:=Name) api boolean table mode).
  Local Notation test v := (observe_effect mode (operand_truth truth v)).

  Lemma observe_truth (before : env) n i v w (k : bool -> W -> Prop) fail :
    stored n before i v ->
    (evaluate api table before mode (call_truth slot i) w
      (λ result, match branch_bit boolean result with
                 | Some b => k b
                 | None => λ _, False
                 end) fail <->
      test v w k fail).
  Proof.
    intros Hv. destruct installed as (f & tag & Hf & Htag & Hservice).
    cbn [call_truth evaluate evaluate_all]. unfold followed.
    destruct Hv as [_ Hread]. rewrite Hf /= Hread /= !observe_success.
    destruct v as [x|z]; last by rewrite !observe_impossible.
    cbn [call_effect as_objects operand_truth fmap option_fmap].
    rewrite observe_lift. etransitivity.
    - apply observe_same. apply Hservice.
    - rewrite observe_chain.
      + apply observe_continues. intros b u. by rewrite observe_success /= Htag.
      + intros _ b u _. by exists (Returned (tag b)),u.
  Qed.

  Lemma decision_correct i n before v yes no
      (left right : evaluation W Id (datum Id)) :
    stored n before i v ->
    implements yes left stored n before ->
    implements no right stored n before ->
    implements (choose_next slot i yes no)
      (followed (test v) (λ b, if b then left else right)) stored n before.
  Proof.
    intros Hv Hy Hn tail w post k Hk. unfold followed.
    cbn [choose_next evaluate_flow].
    rewrite -(observe_truth _ _ _ _ _ (λ b u, (if b then left else right) u k
      (λ e, post (Raised e))) _ Hv).
    apply evaluate_continues. intros value u.
    destruct (branch_bit boolean value) as [[]|]; [by apply Hy|by apply Hn|done].
  Qed.

  Lemma guard_correct take i n before v other (rhs : evaluation W Id (datum Id)) :
    stored n before i v ->
    implements other rhs stored n before ->
    implements (guard_next slot take i other)
      (followed (test v) (λ b, if Bool.eqb take b then rhs else λ w k _, k v w))
      stored n before.
  Proof.
    intros Hv Hother tail w post k Hk.
    have Hkeep : implements (keep i) (λ w k _, k v w) stored n before by apply keep_slot.
    destruct take; unfold guard_next.
    - rewrite (decision_correct _ _ _ _ _ _ _ _ Hv Hother Hkeep _ w post k Hk).
      unfold followed. apply observe_continues. by intros [] u.
    - rewrite (decision_correct _ _ _ _ _ _ _ _ Hv Hkeep Hother _ w post k Hk).
      unfold followed. apply observe_continues. by intros [] u.
  Qed.
End Service.
