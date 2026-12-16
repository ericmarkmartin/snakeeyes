From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheProgram CacheBuilder
  CacheInstallScene CacheInstallChecks.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition BuilderExecute CacheInstallExample.
From SnakeEyes.CAPI Require Import Reference AsciiConversion ImportCache.
From SnakeEyes.Examples.ImportCache Require Import Code Built.
Require SnakeEyes.Runtime.CacheScene.

Section Clients.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (scene * option nat)}.
  Variable runtime : world scene nat -> option nat -> iProp Σ.
  Variable owned : loc -> nat -> iProp Σ.
  Variable client api : loc.
  Local Notation pool := CacheScene.pool.
  Local Notation table := CacheScene.primary.

  (* Every case checks the complete callback trace. The C side keeps
     the successful occurrence. The separate graph side releases it
     and returns to precisely its initial ordinary owner multiset. *)
  Theorem wp_install k arg rs :
    fntbl_entry client (impl_client_add_ref api) -∗
    ref_api (insertion operations) runtime owned api -∗
    name arg (input k) -∗ runtime (start k,rs) None -∗
    WP from_bytes client arg {{ v, name arg (input k) ∗
      new_ref_result runtime owned (outcome k)
        (final k,register rs (issued Some (outcome k))) v ∗
      ∃ γ η, group_facts γ (records pool) ∗ root γ table ∗
        counted γ pool η (closing operations (outcome k) (final k)) roots (pending (outcome k)) }}.
  Proof.
    iIntros "Hfn Hapi Hname Hw".
    iMod (start_case k) as (γ η) "(Hfacts & Htable & Hg)".
    iPoseProof (wp_graph_closed operations table pool γ η runtime owned client api
      arg (input k) (start k) rs roots (outcome k) (final k) services (recorded k)
      with "[Hfn Hapi] Hname Hw [Htable Hg]") as "H"; [by iFrame|by iFrame|].
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iExists γ,η. by iFrame.
  Qed.
End Clients.
