From Stdlib Require Import String ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Interop NativeExamples
  Participants CallExecution.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionExact ExpressionFrame
  FrameSteps Flow FlowExact FlowControl Conditional ConditionalTruth ConditionalExact
  ConditionalPath SavedGlobalModel SavedGlobalProgram LazyModel LazyOutcome.

Local Open Scope string_scope.
Local Open Scope nat_scope.

(* Only the prefix has a fixed behavior. The selected call may change
   hidden state, fail or have no result. Its actual post-state is the
   initial state of the previously captured outer callable. *)
Definition lazy_suffix {V} (calls : positional V nat nat) take bit y w : effect V nat nat :=
  match w with
  | PickAndRaise => λ v r t, r = Raised 7 ∧ t = v
  | _ => if Bool.eqb take bit then calls 8 [y] else succeed 2
  end.

Section Path.
  Context {V A B : Type}.
  Variable choose : nat -> list nat -> V -> destination global_frame callback.
  Variable api : expression_runtime V nat.
  Variable native : participant V nat nat (option callback) A B.
  Variable take bit : bool.
  Variable truth : nat -> effect V bool nat.
  Local Notation bodies := (lazy_bodies take bit).
  Local Notation host := (flow_participant api read_bit bodies).
  Local Notation calls := (call (stack_semantics (mixed choose host native))).
  Local Notation effective := (replace_calls api calls).
  Hypothesis installed : supplies_truth effective truth read_bit lazy_outer_table 0.
  Variable y : nat.
  Local Notation term := (term_at effective truth lazy_outer_table (lazy_inputs y)).
  Local Notation path := (term_path effective truth lazy_outer_table (lazy_inputs y) Possible).

  Lemma lazy_operand_path v w t :
    effect_at (truth 2) v (trigger_reply bit w) t ->
    (w ≠ PickAndRaise -> Bool.eqb take bit = true ->
      effect_at (resolve_global api 12) t (Returned 8) t) ->
    path (lazy_operand take) v (lazy_suffix calls take bit y w) t.
  Proof.
    intros Htruth Hread.
    have Hx : term (lazy_local "x") v (Returned (ObjectValue 2)) v
      by apply strict_at, exact_local.
    have [Hw|Hnormal] : w = PickAndRaise ∨ w ≠ PickAndRaise by destruct w; auto.
    - subst w. have He := proj2 (test_raised _ _ _ _ _ _ _ _ _ _ Hx Htruth) take lazy_fallback.
      intros k fail. rewrite He. by rewrite (observe_at _ _ t (Raised 7) t _ _ (λ _ _, iff_refl _)).
    - have Hb : effect_at (truth 2) v (Returned bit) t by destruct w.
      eapply guard_path; [exact Hx|exact Hb|].
      destruct (Bool.eqb take bit) eqn:Htake.
      + have Hop : lazy_suffix calls take bit y w = calls 8 [y]
          by destruct w; try done; rewrite /lazy_suffix Htake.
        rewrite Hop. eapply call_path with (fn:=8) (xs:=[y]).
        * apply strict_at. eapply exact_global with (name:=12) (key:=target_key)
            (out:=Returned 8); [done|by apply Hread].
        * eapply terms_cons with (x:=y) (out:=Returned []).
          -- by apply strict_at, exact_local.
          -- done.
      + by destruct w; try done; rewrite /lazy_suffix Htake.
  Qed.

  Theorem lazy_invocation v w t :
    choose 10 [2;y] v = PythonFrame Outer ->
    effect_at (resolve_global api 12) v (Returned (selected_target w)) v ->
    effect_at (truth 2) v (trigger_reply bit w) t ->
    (w ≠ PickAndRaise -> Bool.eqb take bit = true ->
      effect_at (resolve_global api 12) t (Returned 8) t) ->
    ∀ r u, calls 10 [2;y] v r u <->
      chain (lazy_suffix calls take bit y w) (λ x, calls (selected_target w) [2;x]) t r u.
  Proof.
    intros Hchoose Hfirst Htruth Hsecond r u.
    rewrite (flow_invoked choose api read_bit bodies native Outer _ _ _ _ _ Hchoose).
    apply (path_on_stack _ _ _ _ _ 9 lazy_params (lazy_expression take)
      [2;y] _ v _ t installed (checked_lazy take bit)).
    eapply last_argument_path with (prefix:=[lazy_local "x"]) (xs:=[2]).
    - apply strict_at. eapply exact_global with (name:=12) (key:=target_key)
        (out:=Returned (selected_target w)); [done|exact Hfirst].
    - eapply terms_cons with (x:=2) (out:=Returned []); [by apply strict_at, exact_local|done].
    - by apply lazy_operand_path.
    - done.
  Qed.
End Path.
