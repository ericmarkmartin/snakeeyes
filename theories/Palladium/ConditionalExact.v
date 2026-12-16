From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionEffects
  ExpressionInterop ExpressionExact Flow Conditional.

Section Exact.
  Context `{EqDecision Name} {W Id : Type}.
  Variable api : expression_runtime W Id.
  Variable truth : Id -> effect W bool Id.
  Variable table : pools Id.
  Variable locals : list (Name * datum Id).
  Local Notation run := (evaluate_term api truth table locals).
  Local Notation obj x := (Returned (ObjectValue x)).

  (* Like expression_at, an exact summary gives the two observation
     modes together. A skipped operand requires no summary at all. *)
  Definition term_at e w out t :=
    ∀ mode k fail, run mode e w k fail <-> dispatch_exit k fail out t.

  Lemma strict_at e w out t :
    expression_at api table locals e w out t -> term_at (Conditional.Strict e) w out t.
  Proof. done. Qed.

  Lemma if_at e yes no w x first b next out t :
    term_at e w (obj x) first -> effect_at (truth x) first (Returned b) next ->
    term_at (select_arm b yes no) next out t ->
    term_at (Conditional.IfElse e yes no) w out t.
  Proof.
    intros He Htest Hbranch mode k fail.
    cbn [evaluate_term]. unfold followed. rewrite He /dispatch_exit /operand_truth.
    rewrite (observe_at _ _ _ _ _ _ _ Htest). destruct b; exact (Hbranch mode k fail).
  Qed.

  Lemma short_at take e rhs w x first b next out t :
    term_at e w (obj x) first -> effect_at (truth x) first (Returned b) next ->
    (if Bool.eqb take b then term_at rhs next out t else out = obj x ∧ t = next) ->
    term_at (Conditional.Guard take e rhs) w out t.
  Proof.
    intros He Htest Hbranch mode k fail.
    cbn [evaluate_term]. unfold followed. rewrite He /dispatch_exit /operand_truth.
    rewrite (observe_at _ _ _ _ _ _ _ Htest) /dispatch_exit.
    destruct (Bool.eqb take b); first exact (Hbranch mode k fail). by destruct Hbranch as [-> ->].
  Qed.

  Lemma test_raised e w x first err t :
    term_at e w (obj x) first -> effect_at (truth x) first (Raised err) t ->
    (∀ yes no, term_at (Conditional.IfElse e yes no) w (Raised err) t) ∧
    (∀ take rhs, term_at (Conditional.Guard take e rhs) w (Raised err) t).
  Proof.
    intros He Htest. split; intros first' second mode k fail; cbn [evaluate_term];
      unfold followed; by rewrite He /dispatch_exit /operand_truth (observe_at _ _ _ _ _ _ _ Htest).
  Qed.

  Definition terms_at args w out t :=
    ∀ mode k fail, evaluate_all (run mode) args w k fail <->
      dispatch_exit (λ xs, k (ObjectValue <$> xs)) fail out t.

  Lemma terms_cons e rest w x mid out t :
    term_at e w (obj x) mid -> terms_at rest mid out t ->
    terms_at (e :: rest) w
      (match out with Returned xs => Returned (x :: xs) | Raised err => Raised err end) t.
  Proof.
    intros He Hrest mode k fail. cbn [evaluate_all]. unfold followed.
    rewrite He /dispatch_exit Hrest. by destruct out.
  Qed.

  Lemma terms_raised e rest w err t :
    term_at e w (Raised err) t -> terms_at (e :: rest) w (Raised err) t.
  Proof. intros H mode k fail. cbn [evaluate_all]. unfold followed. by rewrite H. Qed.

  Lemma term_call f args w fn first xs next out t :
    term_at f w (obj fn) first -> terms_at args first (Returned xs) next ->
    effect_at (call_object api fn xs) next out t ->
    term_at (Conditional.Call f args) w (tagged_exit ObjectValue out) t.
  Proof.
    intros Hf Hargs Hrun mode k fail. cbn [evaluate_term]. unfold followed.
    rewrite Hf /dispatch_exit Hargs /dispatch_exit /call_effect as_objects_values.
    exact (observe_at _ _ _ _ _ _ _ (lift_value_at ObjectValue _ _ _ _ Hrun)).
  Qed.

  Lemma term_argument_raised f args w fn first err t :
    term_at f w (obj fn) first -> terms_at args first (Raised err) t ->
    term_at (Conditional.Call f args) w (Raised err) t.
  Proof.
    intros Hf Hargs mode k fail. cbn [evaluate_term]. unfold followed.
    by rewrite Hf /dispatch_exit Hargs.
  Qed.
End Exact.
