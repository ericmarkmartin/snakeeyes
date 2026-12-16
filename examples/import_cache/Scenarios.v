From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheProgram CacheProfile
  CacheScene CacheSchedule.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition CacheExecution CacheExample.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.Examples.ImportCache Require Import Rechecked Execution.

Section Scenarios.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable runtime : world scene nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable exception_type : world scene nat -> nat -> loc.
  Variable client get decref probe : loc.

  (* Bootstrap a separate graph run with one occurrence of the key.
     The generated C side may have any surrounding multiset. Both
     outcomes include every callback and the same pending exception. *)
  Theorem wp_scenario ptr k rs :
    status_services (profile callbacks) runtime receiver owned exception_type
      client get decref probe -∗
    receiver ptr name -∗ runtime (start k,rs) None -∗
    WP call_ptr client ptr {{ v, receiver ptr name ∗
      runtime (final k,rs) (pending (reply k)) ∗ ⌜val_to_Z v i32 = Some (code (reply k))⌝ ∗
      ∃ γ η, group_facts γ (records pool) ∗ root γ name ∗
        counted γ pool η (final k) initial_roots (pending (reply k)) }}.
  Proof.
    iIntros "Hsvc Hp Hw".
    iMod (begin_case k) as (γ η) "(Hfacts & Hname & Hg)".
    iPoseProof (wp_agreement callbacks runtime receiver owned exception_type
      client get decref probe pool γ η ptr name (start k) rs initial_roots (reply k) (final k)
      supported_scene (recorded k) with "Hsvc Hp Hw Hname Hg") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ [$ H]]".
    iDestruct "H" as (z Hz) "[-> [Hname Hg]]". iSplit; first done.
    iExists γ,η. by iFrame.
  Qed.
End Scenarios.
