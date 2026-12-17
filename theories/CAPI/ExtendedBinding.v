From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Evaluation ExtendedStages.
From SnakeEyes.Iris Require Import Contract GuardedUnary EncodedResult ExtendedBinding.
From SnakeEyes.CAPI Require Import Binding Reference Evaluation.

Section Binding.
  Context `{!refinedcG Σ} {W A O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Local Notation input := (extended_input receiver).
  Local Notation output := (optional_ref owned).

  Definition compact_extended (p : profile W A O E) valid api :=
    spec runtime input output p valid (projected_binding (call_extended api) id).

  Theorem extended_equiv (m : evaluator W A O E) api :
    extended_api m runtime receiver owned api ⊣⊢
      compact_extended (ExtendedStages.project m) (condition m (max_int i32)) api.
  Proof.
    exact (ExtendedBinding.projection runtime input output m (max_int i32)
      (projected_binding (call_extended api) id)).
  Qed.

  Lemma wp_selected_extended p (valid : W -> request O -> Prop) api arg env params w :
    valid w (env,params) ->
    compact_extended p valid api -∗ input arg env params -∗ runtime w None -∗
    WP call_extended api arg {{ v,input arg env params ∗ ∃ out t,
      ⌜evaluate p (env,params) w out t⌝ ∗
      output (encode_result id None out).1 v ∗ runtime t (Effects.pending out) }}.
  Proof.
    iIntros (Hv) "Hapi Harg Hw". iEval (rewrite /compact_extended /spec guarded_equiv) in "Hapi".
    by iApply ("Hapi" $! arg (env,params) w with "[//] Harg Hw").
  Qed.
End Binding.
