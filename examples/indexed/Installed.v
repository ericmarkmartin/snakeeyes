From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length Indexed ItemInstall.
From SnakeEyes.CAPI Require Import Indexed Reference Sequence.
From SnakeEyes.Examples.Indexed Require Import Code Proof.

Section Installed.
  Context `{!refinedcG Σ}.
  Variable count : length_value (max_int ssize_t).
  Variable runtime : item_world -> option unit -> iProp Σ.
  Variable receiver owned_ref : loc -> nat -> iProp Σ.

  (* The supplied length is two. Applying it once to -3 selects -1.
     The getter installed during the length call returns the box itself. *)
  Lemma wp_replaced_getter client api p i :
    length_Z count = 2 -> val_to_Z i ssize_t = Some (-3) ->
    fntbl_entry client (impl_client_sequence_get api) -∗
    sequence_get_spec (installed_sequence count) runtime receiver owned_ref api -∗
    receiver p 2%nat -∗ runtime conversion_world None -∗
    WP call_index client p i {{ v, receiver p 2%nat ∗
      optional_ref owned_ref (Some 7%nat) v ∗ runtime fetch_finished None }}.
  Proof.
    iIntros (Hcount Hi) "Hfn Hapi Hp Hw".
    iPoseProof (wp_sequence_get_client runtime receiver owned_ref (installed_sequence count)
      client api p i (-3) 2%nat conversion_world Hi with "Hfn Hapi Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hread) "Hresult".
    destruct (proj1 (adjusted_item_fetch count Hcount out after) Hread) as [-> ->]. by iFrame.
  Qed.
End Installed.
