From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Objects FrameScopes Evaluation EvalScene EvalTrace.
From SnakeEyes.Iris Require Import Ownership EvalInputs EvalExample EvalSweep.
From SnakeEyes.CAPI Require Import Reference Evaluation.
From SnakeEyes.Examples.Evaluation Require Import Code Stages Surface.

Section Cases.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable sc : scopes scene bool nat nat.
  Variable runtime : scene -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client api : loc.
  Local Notation env := EvalScene.input.
  Local Notation args := (Evaluation.input receiver).
  Local Notation call := (call_eval client).
  Local Notation code := (fntbl_entry client (impl_client_eval api)).
  Local Notation entry := (eval_api (EvalTrace.model sc) runtime receiver owned api).
  Local Notation result := (new_ref_result runtime owned).
  Local Notation graph k :=
    (Stages.kept pool (env k) (outcome k) (final k)).

  Theorem wp_case k arg :
    code -∗ entry -∗ args arg (env k) -∗ runtime (initial k) None -∗
      WP call arg {{ v,args arg (env k) ∗ result (outcome k) (final k) v ∗ graph k }}.
  Proof.
    exact (wp_with_graph EvalScene.services sc shape_of dictionary mapping runtime receiver
      owned client api pool arg (env k) (initial k) _ _ (admissible sc k)
      closed_pool (rooted_inputs k) safe (recorded k)).
  Qed.

  (* A failed activation releases the constructed function under
     the pending arity exception. It cannot reach dispatch. *)
  Lemma wp_missing arg :
    code -∗ entry -∗ args arg (env MissingArgument) -∗ runtime (initial MissingArgument) None -∗
    WP call arg {{ v,args arg (env MissingArgument) ∗
      (⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (final MissingArgument) (Some arity_error)) ∗
      graph MissingArgument }}.
  Proof. exact (wp_case MissingArgument arg). Qed.

  Lemma wp_same_mapping co g l :
    code -∗ entry -∗ args (co,g,l) (env Alias) -∗ runtime (initial Alias) None -∗
    WP call (co,g,l) {{ v,
      (receiver co code_id ∗ receiver g global_id ∗ (⌜l.2 ≠ 0⌝ ∗ receiver l global_id)) ∗
      (optional_ref owned (Some global_id) v ∗ runtime (final Alias) None) ∗ graph Alias }}.
  Proof. exact (wp_case Alias (co,g,l)). Qed.

  (* The logical run keeps the marker alive through an actual sweep.
     [EvalSweep.retire_marker] consumes that marker root separately.
     The C client's owned return remains in the C binding. *)
  Local Notation k := InstallModule.
  Theorem wp_replacement arg :
    code -∗ entry -∗ args arg (env k) -∗ runtime (initial k) None -∗
    WP call arg {{ v,args arg (env k) ∗
      (optional_ref owned (Some new_marker) v ∗ runtime (final k) None) ∗
      ∃ γ η,resources (root γ) (env k) ∗ retained_marker γ η }}.
  Proof.
    iIntros "Hfn Hapi Harg Hw".
    iPoseProof (wp_case k arg with "Hfn Hapi Harg Hw") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "[Hargs [Hr Hgraph]]".
    iDestruct "Hgraph" as (γ η) "(Hfacts & Hin & Hout)".
    iMod (keep_marker γ η with "Hfacts Hout") as "Hmarker".
    iModIntro. iFrame "Hargs Hr". iExists γ,η. by iFrame.
  Qed.
End Cases.
