From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheProgram CacheProfile
  CacheBuilder CachePairScene CachePairChecks.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition CachePair CachePairExample.
From SnakeEyes.CAPI Require Import Binary Reference AsciiConversion AddThenGet.
From SnakeEyes.Examples.ImportCache Require Import Linked.
Require SnakeEyes.Runtime.CacheScene.

Section Clients.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable runtime : world scene nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client make invoke drop : loc.
  Local Notation pool := CacheScene.pool.
  Local Notation table := CacheScene.primary.
  Local Notation calls := (AddThenGet.services (insertion operations) (profile lookups)
    runtime receiver owned client make invoke drop).

  Definition finished k :=
    (∃ γ η, group_facts γ (records pool) ∗ root γ key ∗ root γ table ∗
      counted γ pool η (CachePair.close operations (outcome k) (final k))
        roots (pending (outcome k)))%I.

  Theorem wp_pair_case k arg ptr rs :
    calls -∗ name arg (input k) -∗ receiver ptr key -∗ runtime (start k,rs) None -∗
    WP call_pair client arg.1 ptr {{ v,
      name arg (input k) ∗ receiver ptr key ∗
      response runtime owned rs (outcome k) (final k) v ∗ finished k }}.
  Proof.
    iIntros "Hcalls Hname Hkey Hw".
    iMod (start_case k) as (γ η) "(Hfacts & Hroot & Htable & Hg)".
    iPoseProof (wp_pair_closed operations runtime receiver owned client make invoke drop
      table pool γ η arg ptr (input k) key (start k) rs roots (outcome k) (final k)
      CachePairExample.services (recorded k) with "Hcalls Hname Hkey Hw Hroot [Htable Hg]")
      as "H"; first by iFrame.
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & Hroot & Htable & Hg)".
    iExists γ,η. by iFrame.
  Qed.

  (* The caller keeps its input loan and an independent occurrence
     of that same logical identity. All intermediate roots were retired. *)
  Corollary wp_key_alias arg ptr rs :
    calls -∗ name arg (input KeyAsValue) -∗ receiver ptr key -∗
    runtime (start KeyAsValue,rs) None -∗
    WP call_pair client arg.1 ptr {{ v,
      name arg (input KeyAsValue) ∗ receiver ptr key ∗
      optional_ref owned (Some key) v ∗
      runtime (final KeyAsValue,rs ⊎ {[+ key +]}) None ∗ finished KeyAsValue }}.
  Proof.
    iIntros "Hcalls Hname Hkey Hw".
    iPoseProof (wp_pair_case KeyAsValue arg ptr rs with "Hcalls Hname Hkey Hw") as "H".
    iApply (wp_wand with "H").
    by iIntros (v) "($ & $ & [$ $] & $)".
  Qed.

  (* The weak-reference callback changes the table during Py_DecRef,
     after both checks accepted the earlier object. *)
  Corollary wp_after_release arg ptr rs :
    calls -∗ name arg (input AtRelease) -∗ receiver ptr key -∗
    runtime (start AtRelease,rs) None -∗
    WP call_pair client arg.1 ptr {{ v,
      name arg (input AtRelease) ∗ receiver ptr key ∗
      optional_ref owned (Some CacheScene.original) v ∗
      runtime (final AtRelease,rs ⊎ {[+ CacheScene.original +]}) None ∗
      ⌜CachePairScene.slot (final AtRelease) = CacheScene.Blocked⌝ ∗ finished AtRelease }}.
  Proof.
    iIntros "Hcalls Hname Hkey Hw".
    iPoseProof (wp_pair_case AtRelease arg ptr rs with "Hcalls Hname Hkey Hw") as "H".
    iApply (wp_wand with "H").
    by iIntros (v) "($ & $ & [$ $] & $)".
  Qed.
End Clients.
