From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result FrameScopes ReplyRoots CompilerScene
  ExpressionScene ExpressionTrace ExpressionGraph.
From SnakeEyes.Iris Require Import Ownership ExpressionExample.
From SnakeEyes.CAPI Require Import AsciiConversion Reference ExpressionClient.
From SnakeEyes.Examples.Compilation Require Import Surface.
Require SnakeEyes.Runtime.EvalScene.

Section Examples.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (state * option nat)}.
  Variable sc : scopes state bool nat nat.
  Variable runtime : state -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client make evaluate drop : loc.
  Local Notation svc := ExpressionScene.services.
  Local Notation globals := EvalScene.global_id.
  Local Notation code := CompilerScene.code_id.
  Local Notation api := (external svc sc runtime receiver owned client make evaluate drop).

  (* The public compiler and evaluator contracts suffice. At the C
     return point the independent logical run has also completed a
     sweep with either the result or the pending error as a root. *)
  Theorem wp_trace k p q h :
    api -∗ name p (raw k) -∗ name q (path k) -∗ receiver h globals -∗ runtime (initial k) None -∗
    WP call client (p,q,h) {{ v,name p (raw k) ∗ name q (path k) ∗ receiver h globals ∗
      new_ref_result runtime owned (outcome k) (final k) v ∗ ∃ γ η,protected γ η k }}.
  Proof.
    iIntros "Hapi Hp Hq Hg Hw".
    iPoseProof (wp_with_graph svc sc (matches sc) (certified sc) runtime receiver owned
      client make evaluate drop pool p q h (arguments k) globals (initial k) _ _
      (prepared _ _) closed_pool globals_live safe (recorded k)
      with "Hapi Hp Hq Hg Hw") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $ & H)".
    iDestruct "H" as (γ η) "(Hfacts & Hg & Hr)".
    iMod (observe γ η k with "Hfacts Hg Hr") as "H". by iExists γ,η.
  Qed.

  (* Returning the running code object leaves an owned occurrence
     after both function and code cleanup. The graph's [close_alias]
     rule consumes the separate logical occurrence. *)
  Lemma wp_code_alias p q h :
    api -∗ name p (raw SameCode) -∗ name q (path SameCode) -∗
    receiver h globals -∗ runtime (initial SameCode) None -∗
    WP call client (p,q,h) {{ v,name p (raw SameCode) ∗ name q (path SameCode) ∗
      receiver h globals ∗ (optional_ref owned (Some code) v ∗ runtime (final SameCode) None) ∗
      ∃ γ η,caller γ η SameCode }}.
  Proof.
    iIntros "Hapi Hp Hq Hg Hw".
    iPoseProof (wp_trace SameCode p q h with "Hapi Hp Hq Hg Hw") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $ & H)".
    iDestruct "H" as (γ η) "H".
    iMod (take_if_raised γ η SameCode with "H") as "H". by iExists γ,η.
  Qed.

  (* The generated client leaves the error pending.
     [take_if_raised] permits the caller's later transfer. *)
  Lemma wp_body_error p q h :
    api -∗ name p (raw BodyError) -∗ name q (path BodyError) -∗
    receiver h globals -∗ runtime (initial BodyError) None -∗
    WP call client (p,q,h) {{ v,name p (raw BodyError) ∗ name q (path BodyError) ∗
      receiver h globals ∗ (⌜val_to_loc v = Some NULL_loc⌝ ∗
        runtime (final BodyError) (Some EvalScene.body_error)) ∗
      ∃ γ η,protected γ η BodyError }}.
  Proof. exact (wp_trace BodyError p q h). Qed.
End Examples.
