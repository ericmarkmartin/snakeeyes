From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheScene
  ImportSurface ImportScene ImportSchedule.
From SnakeEyes.Iris Require Import Ownership Collection CountedTransition RegisteredResult
  ImportExample.
From SnakeEyes.CAPI Require Import Unary Reference DirectImport.
From SnakeEyes.Examples.ImportLevel Require Import Code Linked.
Require SnakeEyes.Iris.CacheExample.

Section Clients.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (ImportScene.state * option nat)}.
  Variable runtime : ImportScene.state -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client api : loc.
  Local Notation calls := (fntbl_entry client (impl_client_top api) ∗
    direct_api (public services) runtime receiver owned api)%I.
  Local Notation take p := (live_argument receiver p (Some name)).
  Local Notation roots := CacheExample.initial_roots.

  Definition retained k :=
    (∃ γ η, group_facts γ (records pool) ∗ root γ name ∗
      returned γ pool η roots (outcome k) (final k))%I.

  Theorem wp_case k p :
    calls -∗ take p -∗ runtime (begin_case k) None -∗
    WP call_ptr client p {{ v, take p ∗ new_ref_result runtime owned (outcome k) (final k) v ∗
      retained k }}.
  Proof.
    iIntros "Hcalls Hp Hw".
    iMod (start_case k) as (γ η) "(Hfacts & Hkey & Hstate)".
    iPoseProof (wp_retained services runtime receiver owned client api pool γ η
      p name (begin_case k) roots (outcome k) (final k) complete (valid k) (recorded k)
      with "Hcalls Hp Hw Hkey Hstate") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & Hkey & Hstate)".
    iExists γ,η. by iFrame.
  Qed.

  (* Independent roots for the input and result remain after all five
     temporary roles have used exactly the same identity. *)
  Corollary wp_alias p :
    calls -∗ take p -∗ runtime (begin_case (Ordinary AllAlias)) None -∗
    WP call_ptr client p {{ v,
      take p ∗ optional_ref owned (Some name) v ∗ runtime (final (Ordinary AllAlias)) None ∗
      ∃ γ η, group_facts γ (records pool) ∗ root γ name ∗ root γ name ∗
        counted γ pool η (final (Ordinary AllAlias)) (roots ⊎ roots) None }}.
  Proof.
    iIntros "Hcalls Hp Hw".
    iPoseProof (wp_case (Ordinary AllAlias) p with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & [$ $] & H)". iExact "H".
  Qed.

  (* Retiring the stale candidate installs the module that both the
     audit callback and loader observe. *)
  Corollary wp_retry p :
    calls -∗ take p -∗ runtime (begin_case RetireInstalls) None -∗
    WP call_ptr client p {{ v,
      take p ∗ optional_ref owned (Some replacement) v ∗ runtime (final RetireInstalls) None ∗
      ⌜imports (final RetireInstalls) = [Auditing name 10 New; Loading name 10 New]⌝ ∗
      retained RetireInstalls }}.
  Proof.
    iIntros "Hcalls Hp Hw".
    iPoseProof (wp_case RetireInstalls p with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & [$ $] & $)".
  Qed.

  Corollary wp_audit_error p :
    calls -∗ take p -∗ runtime (begin_case AuditRaises) None -∗
    WP call_ptr client p {{ v,
      take p ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime (final AuditRaises) (Some key_error) ∗
      ⌜imports (final AuditRaises) = [Auditing name 13 New]⌝ ∗ retained AuditRaises }}.
  Proof.
    iIntros "Hcalls Hp Hw".
    iPoseProof (wp_case AuditRaises p with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & [$ $] & $)".
  Qed.
End Clients.
