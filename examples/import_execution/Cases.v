From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheProgram ModuleMetadata
  ExecProgram ExecScene ExecTrace.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition RegisteredResult ExecExample.
From SnakeEyes.CAPI Require Import Reference ImportExecution ExecBinding.
From SnakeEyes.Examples.ImportExecution Require Import Code Execution.
Require SnakeEyes.Runtime.CacheScene.

(* This service is required only on the concrete initial worlds and
   code object. It is silent about invoking malformed programs. *)
Definition valid_call (w : world stage nat) co := w.1 = start (plan w.1) ∧ co = code.

Section Cases.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (stage * option nat)}.
  Variable runtime : world stage nat -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client api : loc.
  Local Notation pool := CacheScene.pool.
  Local Notation model := (ExecProgram.counted operations).
  Local Notation services := (fntbl_entry client (impl_client_exec_objects api) ∗
    compact model valid_call runtime receiver owned api)%I.
  Local Notation args := (loans receiver).

  Definition finished k :=
    (∃ γ η,group_facts γ (records pool) ∗ caller γ k ∗
      CountedTransition.counted γ pool η (close cache (outcome k) (final k))
        (initial k) (pending (outcome k)))%I.

  Theorem wp_case k ptrs rs :
    services -∗ args ptrs (argument k) -∗ runtime (start k,rs) None -∗
    WP object_call client ptrs {{ v,args ptrs (argument k) ∗
      reply runtime owned rs (outcome k) (final k) v ∗ finished k }}.
  Proof.
    iIntros "Hcall Ha Hw".
    have Hv : valid_call (start k,rs) (ModuleMetadata.code (argument k)) by destruct k.
    iMod (begin_case k) as (γ η) "(Hfacts & Hcaller & Hg)".
    iPoseProof (wp_graph_closed operations valid_call runtime receiver owned client api
      table pool γ η ptrs (argument k) (start k) rs (initial k) (outcome k) (final k)
      ExecExample.services Hv (recorded k) with "Hcall Ha Hw Hcaller Hg") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & Hcaller & Hg)".
    iExists γ,η. by iFrame.
  Qed.

  (* No disjointness of the name, source or compiled path is required.
     All three inputs survive alongside an independent owned result. *)
  Corollary wp_alias ptrs rs :
    services -∗ args ptrs (argument Aliased) -∗ runtime (start Aliased,rs) None -∗
    WP object_call client ptrs {{ v,args ptrs (argument Aliased) ∗
      optional_ref owned (Some key) v ∗ runtime (final Aliased,rs ⊎ {[+ key +]}) None ∗
      finished Aliased }}.
  Proof.
    iIntros "Hcall Ha Hw". iPoseProof (wp_case Aliased ptrs rs with "Hcall Ha Hw") as "H".
    iApply (wp_wand with "H").
    by iIntros (v) "($ & [$ $] & $)".
  Qed.

  Corollary wp_cleanup_error ptrs rs :
    services -∗ args ptrs (argument CleanupError) -∗ runtime (start CleanupError,rs) None -∗
    WP object_call client ptrs {{ v,args ptrs (argument CleanupError) ∗
      optional_ref owned None v ∗ runtime (final CleanupError,rs) (Some bad_delete) ∗
      ⌜slot (final CleanupError) = CacheScene.Old⌝ ∗ finished CleanupError }}.
  Proof.
    iIntros "Hcall Ha Hw". iPoseProof (wp_case CleanupError ptrs rs with "Hcall Ha Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & [$ $] & $)".
  Qed.

  Corollary wp_removed_after_read ptrs rs :
    services -∗ args ptrs (argument AfterLookup) -∗ runtime (start AfterLookup,rs) None -∗
    WP object_call client ptrs {{ v,args ptrs (argument AfterLookup) ∗
      optional_ref owned (Some replace) v ∗
      runtime (final AfterLookup,rs ⊎ {[+ replace +]}) None ∗
      ⌜slot (final AfterLookup) = CacheScene.Missing⌝ ∗ finished AfterLookup }}.
  Proof.
    iIntros "Hcall Ha Hw". iPoseProof (wp_case AfterLookup ptrs rs with "Hcall Ha Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & [$ $] & $)".
  Qed.
End Cases.
