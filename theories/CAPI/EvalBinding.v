From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Evaluation EvalStages.
From SnakeEyes.Iris Require Import Contract EvalBinding.
From SnakeEyes.CAPI Require Import Reference ObjectCall Evaluation.

Section Binding.
  Context `{!refinedcG Σ} {W A O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Definition compact p valid api :=
    spec runtime (input receiver) (p : profile W A O E) valid
      (object_binding owned (call_eval api)).

  Theorem eval_equiv (m : evaluator W A O E) api :
    eval_api m runtime receiver owned api ⊣⊢
      compact (project m) (λ w env,valid m w env Evaluation.empty) api.
  Proof.
    exact (Iris.EvalBinding.projection runtime (input receiver)
      m (object_binding owned (call_eval api))).
  Qed.

  Lemma wp_selected p (valid : W -> environment O -> Prop) api arg env w :
    valid w env ->
    compact p valid api -∗ input receiver arg env -∗ runtime w None -∗
    WP call_eval api arg {{ v,input receiver arg env ∗
      object_post runtime owned (evaluate p env w) v }}.
  Proof.
    iIntros (Hv) "#Hapi Harg Hw". rewrite object_resources_equiv.
    by iApply ("Hapi" $! arg env w with "[//] Harg Hw").
  Qed.
End Binding.
