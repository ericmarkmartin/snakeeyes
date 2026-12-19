From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Immortal OptionalAttrFrame OptionalAttrRoute
  OptionalAttr OptionalAttrIndicator OptionalAttrExact.
From SnakeEyes.Examples.CFunctions Require Import PresenceLast PresenceFaultClient.

(* Expose the dictionary walk, including suppression, below the
   generated checked-presence client. This leaves no premise about
   the public status integer or the contents of the output slot. *)
Module PresenceDictionary.
  Section Walk.
    Context `{!refinedcG Σ}.
    Variable e : attr_symbols.
    Variable api p q t : loc.
    Local Notation header := (attr_header p q t (oa_generic e)).

    Lemma found x n (P : iProp Σ) :
      x ≠ NULL_loc ->
      fntbl_entry api (optional_attribute e) -∗ attr_checks e -∗ header -∗
      (header -∗ WP attr_dict e p q {{ v, ⌜v = val_of_loc x⌝ ∗ full_count x n 1 ∗ P }}) -∗
      PresenceLast.hit api p q x n P.
    Proof.
      iIntros (Hnz) "Hfn Hchecks Hheader Hwalk". iIntros (slot) "Hslot".
      iApply (wp_optional_hit e api p q t slot x (full_count x n 1 ∗ P) Hnz
        with "Hfn Hchecks Hheader Hslot").
      iIntros "Hheader".
      iApply (wp_wand with "(Hwalk Hheader)"). iIntros (v) "($ & Hcount & $)".
      iAssert (loc_in_bounds x 0) as "#Hb".
      { iDestruct "Hcount" as "[#Hbound _]". iApply (loc_in_bounds_shorten with "Hbound"). lia. }
      iFrame. by iApply wp_if_precond_alloc.
    Qed.

    Context {W E : Type}.
    Variable runtime : W -> option E -> iProp Σ.

    Lemma empty w err :
      fntbl_entry api (optional_attribute e) -∗ attr_checks e -∗ attr_probe runtime e -∗
      header -∗
      (header -∗ WP attr_dict e p q {{ v, ⌜v = val_of_loc NULL_loc⌝ ∗ runtime w err }}) -∗
      PresenceFault.null_read api p q (attr_null_code err) (runtime w err).
    Proof.
      iIntros "Hfn Hchecks Hprobe Hheader Hwalk". iIntros (slot) "Hslot".
      by iApply (wp_optional_null e api p q t runtime slot w err
        with "Hfn Hchecks Hprobe Hheader Hslot Hwalk").
    Qed.
  End Walk.
End PresenceDictionary.
