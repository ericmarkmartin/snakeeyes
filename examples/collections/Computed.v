From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result EffectTrace Collections.
From SnakeEyes.CAPI Require Import Unary Reference Collections.
From SnakeEyes.Examples.Collections Require Import Code Proof.

Section Clients.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : collection_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.

  Lemma wp_collect_at op client api p x w out next :
    allowed m op w x ->
    effect_at (collect_call m op x) w out next ->
    fntbl_entry client (collect_client op api) -∗
    collect_spec m runtime receiver owned op api -∗ receiver p x -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p x ∗ new_ref_result runtime owned out next v }}.
  Proof.
    iIntros (Hallowed Hcall) "Hfn Hapi Hp Hw".
    iPoseProof (wp_collect_client m runtime receiver owned op client api p x w Hallowed
      with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r last Hstep) "H". by apply Hcall in Hstep as [-> ->].
  Qed.
End Clients.
