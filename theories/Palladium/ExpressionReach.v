From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionSequence.

(* Successes of a prefix are the only inputs its continuation can
   see. The continuing program may need evidence just on those
   states, even when the prefix can also fail or get stuck. *)
Module Prefix.
  Section Laws.
    Context {W Id A : Type}.
    Local Notation family T := (observation -> evaluation W Id T).
    Implicit Types (run : family A) (k : A -> W -> Prop).
    Definition returns run w x t :=
      run Possible w (λ y u, y = x ∧ u = t) (λ _ _, False).

    Record compositional run : Prop := {
      monotone : ∀ w (p q : A -> W -> Prop),
        (∀ v t, p v t -> q v t) ->
        run Possible w p (λ _ _, False) -> run Possible w q (λ _ _, False);
      reachable : ∀ mode w k k' fail,
        (∀ x t, returns run w x t -> (k x t <-> k' x t)) ->
        (run mode w k fail <-> run mode w k' fail)
    }.

    Lemma pure x : compositional (λ _ w k _, k x w).
    Proof.
      constructor; first by intros w p q H; apply H.
      intros mode w k k' fail H. by apply H.
    Qed.

    Lemma observe (op : effect W A Id) : compositional (λ mode, observe_effect mode op).
    Proof.
      constructor.
      - intros w p q H ([x|e] & t & Hr & Hp); last done.
        exists (Returned x),t. split; first done. by apply H.
      - intros mode w k k' fail H. apply observe_reachable.
        intros x t Hr. apply H. by exists (Returned x),t.
    Qed.

  End Laws.

  Section Sequence.
    Context {W Id A B : Type}.
    Local Notation family T := (observation -> evaluation W Id T).
    Lemma then_do (run : family A) (next : A -> family B) :
      compositional run -> (∀ x, compositional (A := B) (next x)) ->
      compositional (A := B) (λ mode, followed (run mode) (λ x, next x mode)).
    Proof.
      intros Hrun Hnext. constructor.
      - intros w p q H. unfold followed. apply (monotone _ Hrun).
        intros v t. by apply (monotone _ (Hnext v)).
      - intros mode w k k' fail H. unfold followed. apply (reachable _ Hrun).
        intros v t Hret. apply (reachable _ (Hnext v)). intros y u Hout.
        apply H. unfold returns, followed in *. eapply (monotone _ Hrun); last exact Hret.
        by intros x a [-> ->].
    Qed.
  End Sequence.

  Section Source.
    Context `{EqDecision Name} {W Id : Type}.
    Variable api : expression_runtime W Id.
    Variable table : pools Id.
    Variable locals : list (Name * datum Id).
    Local Notation run m := (evaluate api table locals m).

    Definition expression e := (λ mode, run mode e).
    Definition arguments xs := (λ mode, evaluate_all (run mode) xs).

    Lemma list_law exprs :
      Forall (λ e, compositional (expression e)) exprs -> compositional (arguments exprs).
    Proof.
      induction 1; cbn [arguments evaluate_all]; first apply pure.
      apply then_do; first done. intros v. apply then_do; first done. intros vs. apply pure.
    Qed.

    Lemma expression_law e : compositional (expression e).
    Proof.
      induction e using Expr.expression_induction; unfold expression in *; cbn [evaluate];
        repeat first [assumption | apply observe | apply list_law; assumption |
          apply then_do | intro].
    Qed.

    Lemma arguments_law args : compositional (arguments args).
    Proof.
      apply list_law. apply Forall_forall. intros e _. apply expression_law.
    Qed.
  End Source.
End Prefix.
