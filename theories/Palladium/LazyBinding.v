From Stdlib Require Import String PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionEffects ExpressionExact
  FrameSteps Flow FlowControl FlowExact ConditionalTruth SavedGlobalModel SavedGlobalProgram LazyModel.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* These two Python frames do not themselves enter other frames. They
   continue to implement the same contracts when the partner changes,
   and can run in worlds containing additional representation state. *)
Section Frames.
  Context {V A B : Type}.
  Variable choose : nat -> list nat -> V -> destination global_frame callback.
  Variable api : expression_runtime V nat.
  Variable native : participant V nat nat (option callback) A B.
  Variable take bit : bool.
  Local Notation bodies := (lazy_bodies take bit).
  Local Notation host := (flow_participant api read_bit bodies).
  Local Notation calls := (call (stack_semantics (mixed choose host native))).
  Local Notation effective := (replace_calls api calls).

  Lemma switch_frame v w t :
    choose 3 [2] v = PythonFrame Switch ->
    effect_at (lookup_field api 2 13) v (switch_answer w) t ->
    effect_at (calls 3 [2]) v (trigger_reply (canonical_bit bit) w) t.
  Proof.
    intros Hsel Htrigger.
    apply (exact_script_call choose api read_bit bodies native Switch);
      [done|by eexists|].
    have Hget : expression_at effective (lazy_switch_table bit)
        (body_locals (Flow.header (bodies Switch)) [2])
        (Expr.GetAttr (Expr.Local (lazy_locals "x")) (Expr.NameLiteral 0))
        v (tagged_exit ObjectValue (switch_answer w)) t.
    { eapply exact_get with (x:=2) (name:=13).
      - by apply exact_local.
      - by apply exact_literal with (name:=13) (key:=trigger_key).
      - exact Htrigger. }
    destruct w.
    2: by apply (proj1 (script_raises _ _ _ _ _ _ _ _ Hget)).
    all: eapply save_at; [exact Hget|by apply finish_at, exact_constant].
  Qed.

  Lemma picker_frame x y v :
    choose 5 [x;y] v = PythonFrame Pick ->
    effect_at (calls 5 [x;y]) v (Returned y) v.
  Proof.
    intros Hsel. apply (exact_script_call choose api read_bit bodies native Pick);
      [done|by eexists|]. by apply finish_at, exact_local.
  Qed.
End Frames.

Lemma supplies_trigger {V} (api : expression_runtime V nat) (truth : nat -> effect V bool nat) bit :
  (∀ v, ∃ w t, effect_at (truth 2) v (trigger_reply bit w) t ∧
    effect_at (call_object api 3 [2]) v (trigger_reply (canonical_bit bit) w) t) ->
  (∀ x v, x ≠ 2 -> effect_at (truth x) v (Raised 7) v ∧
    effect_at (call_object api 3 [x]) v (Raised 7) v) ->
  supplies_truth api truth read_bit lazy_outer_table 0.
Proof.
  intros Hframe Hfallback. exists 3, canonical_bit. split; first done.
  split; first apply read_canonical. intros x v r t.
  destruct (Nat.eq_dec x 2) as [->|Hx].
  - destruct (Hframe v) as (w & u & Htruth & Hcall). rewrite Hcall. destruct w.
    + by rewrite (chain_at _ _ _ _ _ Htruth).
    + by rewrite (chain_error_at _ _ _ _ _ Htruth).
    + by rewrite (chain_at _ _ _ _ _ Htruth).
  - destruct (Hfallback _ v Hx) as [Htruth Hcall].
    by rewrite Hcall (chain_error_at _ _ _ _ _ Htruth).
Qed.
