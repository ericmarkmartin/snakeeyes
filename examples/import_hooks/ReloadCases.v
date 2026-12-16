From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheScene
  ReloadScene ReloadSchedule.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedTransition
  RegisteredResult ReloadExample.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.Examples.ImportHooks Require Import Reload.

Section Clients.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (ReloadScene.state * option nat)}.
  Variable runtime : ReloadScene.state -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client make invoke dec : loc.
  Local Notation direct k := (Reload.direct (fixture k) runtime receiver owned client invoke).
  Local Notation both k := (calls (fixture k) runtime receiver owned client make invoke dec).
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation graph γ η := (counted γ pool η).
  Local Notation reply := (new_ref_result runtime owned).
  Local Notation pair γ x := (root γ interned ∗ root γ x)%I.

  Lemma wp_case k p :
    direct k -∗ receiver p (obj k) -∗ runtime (start k) None -∗
    WP call_ptr client p {{ v,receiver p (obj k) ∗ reply (outcome k) (final k) v ∗
      ∃ γ η, facts γ ∗ pair γ (obj k) ∗
        returned γ pool η (roots (obj k)) (outcome k) (final k) }}.
  Proof.
    iIntros "Hcalls Hp Hw".
    iMod (begin_case k _ (module_live k)) as (γ η) "(Hfacts & [Hkey Hobj] & Hs)".
    iPoseProof (wp_direct_graph (fixture k) runtime receiver owned client invoke pool γ η
      p (obj k) (start k) (roots (obj k)) (outcome k) (final k) (supported_case k) (recorded k)
      with "Hcalls Hp Hw Hkey Hobj Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & Hkey & Hobj & Hr)".
    iExists γ,η. by iFrame.
  Qed.

  Theorem wp_chain k p :
    both k -∗ receiver p name -∗ runtime (start k) None -∗
    WP call_ptr client p {{ v,receiver p name ∗ reply (response k) (delivered k) v ∗
      ∃ γ η, facts γ ∗ pair γ name ∗ returned γ pool η (roots name) (response k) (delivered k) }}.
  Proof.
    iIntros "Hcalls Hp Hw".
    iMod (begin_case k _ key_live) as (γ η) "(Hfacts & [Hkey Hname] & Hs)".
    iPoseProof (wp_both_graph (fixture k) runtime receiver owned client make invoke dec pool γ η
      p name (start k) (roots name) (response k) (delivered k) (supported_case k) (recorded_both k)
      with "Hcalls Hp Hw Hkey Hname Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & Hkey & Hname & Hr)".
    iExists γ,η. by iFrame.
  Qed.

  (* With both table entries gone, the C result still owns the object
     that served as the imported module and the reload library. *)
  Corollary wp_shared p :
    both Shared -∗ receiver p name -∗ runtime (start Shared) None -∗
    WP call_ptr client p {{ v,receiver p name ∗ optional_ref owned (Some original) v ∗
      runtime (delivered Shared) None ∗
      ⌜slot (delivered Shared) = Missing ∧ installed (delivered Shared) = false⌝ ∗
      ∃ γ η, facts γ ∗ pair γ name ∗ root γ original ∗
        graph γ η (delivered Shared) (roots name ⊎ {[+ original +]}) None }}.
  Proof.
    iIntros "Hcalls Hp Hw". iPoseProof (wp_chain Shared p with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & [$ $] & H)".
    iSplit; [done|iExact "H"].
  Qed.

  Corollary wp_pending p :
    both BadMethod -∗ receiver p name -∗ runtime (start BadMethod) None -∗
    WP call_ptr client p {{ v,receiver p name ∗ ⌜val_to_loc v = Some NULL_loc⌝ ∗
      runtime (delivered BadMethod) (Some type_error) ∗
      ∃ γ η, facts γ ∗ pair γ name ∗ graph γ η (delivered BadMethod) (roots name) (Some type_error) }}.
  Proof.
    iIntros "Hcalls Hp Hw". iPoseProof (wp_chain BadMethod p with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & [$ $] & H)".
    iDestruct "H" as (γ η) "(Hfacts & Hpair & [_ Hs])".
    iExists γ,η. by iFrame.
  Qed.
End Clients.
