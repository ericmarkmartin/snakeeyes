From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ObjectInit.
From SnakeEyes.Iris Require Import ObjectInit.
From SnakeEyes.CAPI Require Import Indexed Memory ObjectInit.
From SnakeEyes.Examples.ObjectInit Require Import Code Proof.
From SnakeEyes.CPython Require Import GCNewCode GenericCode GenericTrack GenericNew.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : init_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable fresh : loc -> O -> O -> instance_layout -> option Z -> val -> iProp Σ.
  Local Notation result := (alloc_postcondition c_target m runtime receiver NULL_loc fresh zero_byte).

  (* The worker returns an untracked object or a null pointer. The
     required tracking call depends on the actual type's GC flag. *)
  Definition untracked_api alloc track : iProp Σ :=
    (□ ∀ h i cls w l n, ⌜val_to_Z i i64 = Some n⌝ -∗
       ⌜layout_at m w cls l ∧ generic_fits c_target l n⌝ -∗
       receiver h cls -∗ runtime w None -∗
       WP call_index alloc h i {{ pending_alloc h track (result h cls w l n) }})%I.

  Theorem wp_PyType_GenericAlloc api track alloc test :
    fntbl_entry api (impl_PyType_GenericAlloc track alloc test) -∗
    fntbl_entry test impl__PyType_HasFeature -∗ untracked_api alloc track -∗
    alloc_api m runtime receiver fresh api.
  Proof.
    iIntros "#Hapi #Htest #Halloc !>" (h i cls w l n Hi Hok) "Hh Hw".
    iApply (wp_generic_track _ _ _ _ _ _ n (result h cls w l n) Hi with "Hapi Htest").
    by iApply ("Halloc" $! h i cls w l n with "[//] [//] Hh Hw").
  Qed.

  Theorem wp_generic_alloc_client client api track alloc test :
    fntbl_entry client (impl_client_generic_alloc api) -∗
    fntbl_entry api (impl_PyType_GenericAlloc track alloc test) -∗
    fntbl_entry test impl__PyType_HasFeature -∗ untracked_api alloc track -∗
    alloc_api m runtime receiver fresh client.
  Proof.
    iIntros "Hclient Hapi Htest Halloc". iApply (wp_generic_alloc with "Hclient").
    by iApply (wp_PyType_GenericAlloc with "Hapi Htest Halloc").
  Qed.

  Theorem wp_stock_new_client client api slot track alloc test :
    fntbl_entry client (impl_client_generic_new api) -∗
    fntbl_entry api impl_PyType_GenericNew -∗ default_slot m runtime receiver slot -∗
    fntbl_entry slot (impl_PyType_GenericAlloc track alloc test) -∗
    fntbl_entry test impl__PyType_HasFeature -∗ untracked_api alloc track -∗
    new_api m runtime receiver fresh owned client.
  Proof.
    iIntros "Hclient Hapi Hslot Hentry Htest Halloc".
    iApply (wp_default_new_client with "Hclient Hapi Hslot").
    by iApply (wp_PyType_GenericAlloc with "Hentry Htest Halloc").
  Qed.
End API.
