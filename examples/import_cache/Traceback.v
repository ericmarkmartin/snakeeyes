From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Effects Modules Objects Weakrefs WeakStorage
  CacheProgram CacheProfile CacheBuilder CachePairScene CachePairChecks CacheTraceback
  TraceRelease.
From SnakeEyes.Iris Require Import Ownership CacheTraceback TraceRelease.
From SnakeEyes.CAPI Require Import Binary Reference AsciiConversion AddThenGet.
From SnakeEyes.Examples.ImportCache Require Import Proof.

Section Lifetime.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (weak_link nat)}.
  Variable runtime : world scene nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client make invoke drop : loc.
  Local Notation add := (insertion operations).
  Local Notation read := (profile lookups).
  Local Notation calls := (services add read runtime receiver owned client make invoke drop).
  Local Notation input_name := (input KeyError).
  Local Notation later dupe :=
    (read_weak (stored_weak hooks) AcquireTarget observer (saved dupe)
      (Returned (Some module_id)) (saved dupe)).

  (* At the C return the error remains pending and the module is
     still observable. Clearing the saved locals is an optional
     subsequent action that consumes the parked graph. *)
  Definition on_return γ κ dupe :=
    (parked γ κ dupe ∗ ⌜later dupe⌝ ∗
     □ (parked γ κ dupe ==∗ completed γ κ dupe ∗ ⌜history dupe⌝))%I.

  Theorem wp_release γ κ dupe arg ptr :
    calls -∗ name arg input_name -∗ receiver ptr key -∗
    runtime (start KeyError,roots) None -∗
    follows γ κ dupe (before_release roots) -∗ root γ module_id -∗
    WP call_pair client arg.1 ptr {{ v,
      name arg input_name ∗ receiver ptr key ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (final KeyError,roots) (Some error_id) ∗ on_return γ κ dupe }}.
  Proof.
    iIntros "(Hfn & Ha & Hg & Hd & Htest) Hname Hkey Hw Hgraph Hr".
    iPoseProof (wp_add_then_get add read runtime receiver owned client make invoke drop
      arg ptr input_name key (start KeyError,roots)
      with "Hfn Ha Hg Hd Htest Hname Hkey Hw") as "H".
    iApply wp_fupd. iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hstep) "[Hout Hw]".
    apply (release_trace roots) in Hstep as [-> Hrelease].
    iMod (replay γ κ dupe after Hrelease with "Hgraph Hr") as "(%Heq & Hpark & %Hread)".
    subst after. iModIntro. iFrame. iSplit; first done.
    iIntros "!> Hpark". iMod (clear_saved with "Hpark") as "[$ %Hlater]".
    by iPureIntro.
  Qed.

  Corollary wp_traceback dupe arg ptr :
    calls -∗ name arg input_name -∗ receiver ptr key -∗
    runtime (start KeyError,roots) None -∗
    WP call_pair client arg.1 ptr {{ v,
      name arg input_name ∗ receiver ptr key ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (final KeyError,roots) (Some error_id) ∗ ∃ γ κ, on_return γ κ dupe }}.
  Proof.
    iIntros "Hcalls Hname Hkey Hw".
    iMod (enter dupe) as (γ κ) "[Hgraph Hr]".
    iPoseProof (wp_release γ κ dupe arg ptr with "Hcalls Hname Hkey Hw Hgraph Hr") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & $ & H)".
    by iExists γ,κ.
  Qed.
End Lifetime.
