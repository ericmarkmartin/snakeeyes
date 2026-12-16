From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Length Truth.
From SnakeEyes.Palladium Require Import Language FrameExecution FixedFrame Decision DecisionTrace TruthTest.

(* A boolean query followed by a constant leaf consumes two instructions.
   An exceptional query exits directly, without entering either leaf. *)
Definition truth_program {F} op i : decision unit F :=
  if_truth i (ThenRun (ReturnConstant (truth_int op true)))
    (ThenRun (ReturnConstant (truth_int op false))).

Definition truth_value {Id} op (out : api_result bool Id) : outcome Id :=
  match out with Returned b => Returned (truth_int op b) | Raised e => Raised e end.
Definition truth_steps {Id} (out : api_result bool Id) :=
  match out with Returned _ => 2 | Raised _ => 1 end.

Lemma truth_value_injective {Id} op (a b : api_result bool Id) :
  truth_value op a = truth_value op b -> a = b.
Proof. destruct op, a as [[|]|], b as [[|]|]; cbv [truth_value truth_int negb]; congruence. Qed.

Section Observation.
  Context {W Id Slot F : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : unit -> runtime_action W Id bool.
  Variable op : truth_operation.
  Variable xs : list Id.
  Variable zs : list Z.
  Variable i : nat.
  Local Notation yes := (ThenRun (Label := unit) (F := F) (ReturnConstant (truth_int op true))).
  Local Notation no := (ThenRun (Label := unit) (F := F) (ReturnConstant (truth_int op false))).

  Lemma truth_suffix r after :
    fixed_decision m ask (decided xs zs yes no r) (after,pending r)
      (Nat.pred (truth_steps r)) (truth_value op r) (after,pending r).
  Proof.
    destruct r as [[|]|e]; apply fixed_body; [apply fixed_constant|apply fixed_constant|apply fixed_final].
  Qed.

  Variable x : Id.
  Variable w : W.
  Hypothesis Hi : xs !! i = Some x.
  Local Notation start := (enter xs zs (truth_program op i)).

  Theorem truth_executions k out τ :
    decision_run m ask start (w,None) k out τ <->
    ∃ r after, ask tt x w r after ∧ k = truth_steps r ∧ out = truth_value op r ∧
      τ = (after,pending r).
  Proof.
    rewrite /truth_program /if_truth /= (test_run m ask _ _ _ _ _ _ _ _ _ _ _ Hi).
    split.
    - intros (r & after & n & -> & Ha & Hrun).
      apply (truth_suffix r after) in Hrun as (-> & -> & ->).
      exists r, after. split; first done. by destruct r.
    - intros (r & after & Ha & -> & -> & ->). exists r, after, (Nat.pred (truth_steps r)).
      split; first by destruct r. split; first done. by apply truth_suffix.
  Qed.

  Corollary truth_run_exact r after :
    decision_run m ask start (w,None) (truth_steps r) (truth_value op r) (after,pending r) <->
    ask tt x w r after.
  Proof.
    rewrite truth_executions. split; last by intros Ha; exists r, after.
    intros (s & mid & Ha & _ & Heq & [= -> _]).
    by apply truth_value_injective in Heq as ->.
  Qed.
End Observation.
