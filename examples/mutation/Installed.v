From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Mutation ItemInstall.
From SnakeEyes.CAPI Require Import Ternary Binary Mutation Status.
From SnakeEyes.Examples.Mutation Require Import Code Proof.

Section Installed.
  Context `{!refinedcG Σ} {m : Z}.
  Variable count : length_value m.
  Variable runtime : item_world -> option unit -> iProp Σ.
  Variable receiver : loc -> nat -> iProp Σ.
  Local Notation writes := (installed_writes count).

  Lemma wp_install_while_converting client api p k q :
    length_Z count = 2 ->
    fntbl_entry client (impl_client_item_set api) -∗
    set_spec runtime receiver writes ItemWrite api -∗
    receiver p 2%nat -∗ receiver k 3%nat -∗ receiver q 2%nat -∗ runtime empty_items None -∗
    WP call_three client p (val_of_loc k) q {{ v,
      receiver p 2%nat ∗ receiver k 3%nat ∗ receiver q 2%nat ∗
      ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime set_finished None }}.
  Proof.
    iIntros (Hcount) "Hfn Hapi Hp Hk Hq Hw".
    iPoseProof (wp_set_client runtime receiver writes ItemWrite client api p k q
      2%nat 3%nat 2%nat empty_items I with "Hfn Hapi Hp Hk Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & $ & H)".
    iDestruct "H" as (out after Hset) "Hresult".
    destruct (proj1 (item_index_set count Hcount out after) Hset) as [-> ->]. by iFrame.
  Qed.

  Lemma wp_installed_delete client api p k :
    fntbl_entry client (impl_client_item_delete api) -∗
    delete_spec runtime receiver writes ItemWrite api -∗
    receiver p 2%nat -∗ receiver k 3%nat -∗ runtime read_finished None -∗
    WP call_pair client p k {{ v, receiver p 2%nat ∗ receiver k 3%nat ∗
      ⌜val_to_Z v i32 = Some 0⌝ ∗ runtime delete_finished None }}.
  Proof.
    iIntros "Hfn Hapi Hp Hk Hw".
    iPoseProof (wp_delete_client runtime receiver writes ItemWrite client api p k
      2%nat 3%nat read_finished I with "Hfn Hapi Hp Hk Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)".
    iDestruct "H" as (out after Hdel) "Hresult".
    destruct (proj1 (item_mapping_delete count out after) Hdel) as [-> ->]. by iFrame.
  Qed.
End Installed.
