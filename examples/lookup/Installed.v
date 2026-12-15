From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup Length ItemInstall.
From SnakeEyes.CAPI Require Import Binary Reference Lookup.
From SnakeEyes.Examples.Lookup Require Import Code Proof.

Section Installed.
  Context `{!refinedcG Σ} {m : Z}.
  Variable count : length_value m.
  Variable runtime : item_world -> option unit -> iProp Σ.
  Variable receiver owned_ref : loc -> nat -> iProp Σ.
  Variable unicode : item_world -> nat -> Prop.

  (* The mapping path passes the original key directly, with no second
     conversion. The getter returns a new reference to that same key. *)
  Lemma wp_installed_get client api p k :
    fntbl_entry client (impl_client_item api) -∗
    get_spec (installed_reads count) runtime receiver owned_ref unicode Item api -∗
    receiver p 2%nat -∗ receiver k 3%nat -∗ runtime set_finished None -∗
    WP call_pair client p k {{ v, receiver p 2%nat ∗ receiver k 3%nat ∗
      optional_ref owned_ref (Some 3%nat) v ∗ runtime read_finished None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hk Hw".
    iPoseProof (wp_get_client (installed_reads count) runtime receiver owned_ref unicode
      Item client api p k 2%nat 3%nat set_finished I with "Hfn Hapi Hp Hk Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hread) "Hresult".
    destruct (proj1 (item_mapping_read count out after) Hread) as [-> ->]. by iFrame.
  Qed.
End Installed.
