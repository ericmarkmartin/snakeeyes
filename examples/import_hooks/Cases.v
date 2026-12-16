From caesium Require Import proofmode.
From iris.base_logic.lib Require Import ghost_var.
From SnakeEyes.Runtime Require Import Result Effects Objects Tracing CacheScene HookScene HookSchedule.
From SnakeEyes.Iris Require Import Ownership Collection Tracing CountedTransition RegisteredResult
  RegisteredStart HookExample.
From SnakeEyes.CAPI Require Import Unary Reference AsciiConversion.
From SnakeEyes.Examples.ImportHooks Require Import Linked.

Section Cases.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_varG Σ (HookScene.state * option nat)}.
  Variable runtime : HookScene.state -> option nat -> iProp Σ.
  Variable receiver owned : loc -> nat -> iProp Σ.
  Variable client api : loc.
  Local Notation key := CacheScene.name.
  Local Notation initial := ({[+ key +]} : gmultiset nat).
  Local Notation facts γ := (group_facts γ (records pool)).
  Local Notation object k := (object_calls (fixture k) runtime receiver owned client api).
  Local Notation bytes b := (bytes_calls (fixture (which b)) runtime owned client api decode).
  Local Notation answer := (new_ref_result runtime owned).

  Lemma wp_case k p :
    object k -∗ receiver p key -∗ runtime start None -∗
    WP call_ptr client p {{ v, receiver p key ∗ answer (outcome k) (final k) v ∗
      ∃ γ η, facts γ ∗ root γ key ∗ returned γ pool η initial (outcome k) (final k) }}.
  Proof.
    iIntros "Hcalls Hp Hw".
    iMod (start_one pool start key closed_pool live_name) as (γ η) "(Hfacts & Hname & Hs)".
    iPoseProof (wp_agree (fixture k) runtime receiver owned client api pool γ η
      p key start initial (outcome k) (final k) (supported_case k) (recorded k)
      with "Hcalls Hp Hw Hname Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iExists γ,η. by iFrame.
  Qed.

  Lemma wp_byte_case b p :
    bytes b -∗ name p (input b) -∗ runtime start None -∗
    WP call_ptr client p.1 {{ v,name p (input b) ∗ answer (response b) (delivered b) v ∗
      ∃ γ η, facts γ ∗ returned γ pool η ∅ (response b) (delivered b) }}.
  Proof.
    iIntros "Hcalls Hp Hw".
    iMod (start_empty pool start closed_pool) as (γ η) "[Hfacts Hs]".
    iPoseProof (wp_agree_bytes (fixture (which b)) runtime owned client api decode pool γ η
      p (input b) start ∅ (response b) (delivered b)
      (supported_case _) decode_ready (bytes_recorded b) with "Hcalls Hp Hw Hs") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iExists γ,η. by iFrame.
  Qed.

  Corollary wp_late_rebind p :
    bytes Valid -∗ name p encoded -∗ runtime start None -∗
    WP call_ptr client p.1 {{ v,name p encoded ∗ optional_ref owned (Some original) v ∗
      ⌜CacheScene.value (HookScene.slot (delivered Valid)) = Some replacement ∧ original ≠ replacement⌝ ∗
      runtime (delivered Valid) None ∗
      ∃ γ η, facts γ ∗ root γ original ∗
        counted γ pool η (delivered Valid) {[+ original +]} None }}.
  Proof.
    iIntros "Hcalls Hp Hw".
    iPoseProof (wp_byte_case Valid p with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & [$ $] & H)".
    iSplit; first by iPureIntro; vm_compute.
    iDestruct "H" as (γ η) "[Hfacts [Hx Hs]]". iExists γ,η. iFrame "Hfacts Hx".
    rewrite -(left_id ∅ disj_union {[+ original +]}). iExact "Hs".
  Qed.

  Corollary wp_namespace_alias p :
    object Alias -∗ receiver p key -∗ runtime start None -∗
    WP call_ptr client p {{ v, receiver p key ∗ optional_ref owned (Some key) v ∗
      runtime (final Alias) None ∗ ∃ γ η, facts γ ∗ root γ key ∗ root γ key ∗
        counted γ pool η (final Alias) (initial ⊎ initial) None }}.
  Proof.
    iIntros "Hcalls Hp Hw".
    iPoseProof (wp_case Alias p with "Hcalls Hp Hw") as "H".
    iApply (wp_wand with "H"). by iIntros (v) "($ & [$ $] & $)".
  Qed.
End Cases.
