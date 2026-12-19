From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Lookup.
From SnakeEyes.CAPI Require Import Binary Reference Lookup Exception.
From SnakeEyes.CPython Require Import OptionalAttrFrame OptionalAttrRoute OptionalAttrApi
  OptionalAttrCustom OptionalAttrCall OptionalAttrMatch.

Section API.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Local Notation public := (attr_public model runtime receiver owned).
  Local Notation raw := (get_post model runtime receiver owned Attribute).

  (* The physical getter contract includes a C pointer fit for the
     result slot. In particular a null result has pointer provenance,
     as required by optional_spec's initialized output cell. *)
  Definition attr_slot_read target p q x name w :=
    (WP call_pair (fn_loc target) p q {{ v, ∃ ptr,
       ⌜v = val_of_loc ptr⌝ ∗ wp_if_precond ptr ∗ raw p q x name w v }})%I.

  Definition attr_dispatch e :=
    (□ ∀ p q x name w, ⌜unicode w name⌝ -∗ receiver p x -∗ receiver q name -∗ runtime w None -∗
      ⌜direct_lookup model Attribute w x = None⌝ ∗ ∃ t target,
        ⌜attr_custom e target⌝ ∗ attr_header p q t target ∗
        (attr_header p q t target -∗ attr_slot_read target p q x name w))%I.

  Lemma attr_slot_checked e target p q x name w :
    direct_lookup model Attribute w x = None ->
    attr_matches model runtime e -∗ clear_spec runtime (clear_missing model) (oa_clear e) -∗
    attr_slot_read target p q x name w -∗
    attr_invoke e target p q (public p q x name w).
  Proof.
    iIntros (Hdirect) "#Hmatch #Hclear Hget".
    iApply (wp_wand with "Hget"). iIntros (v) "H".
    iDestruct "H" as (ptr ->) "(Htest & Hp & Hq & H)".
    iDestruct "H" as (out after Hget) "H". iExists ptr. iSplit; first done.
    iFrame "Htest". destruct out as [y|err].
    - iDestruct "H" as "[Href Hw]". iDestruct "Href" as (l [Hl Hnz]) "Href".
      rewrite val_to_of_loc in Hl. injection Hl as <-.
      rewrite decide_False; last by intros H; rewrite H in Hnz.
      iExists (Returned (Some y)),after. iSplit; first done.
      iFrame "Hp Hq". iSplit.
      { iPureIntro. rewrite /optional_lookup Hdirect. by apply Found. }
      iFrame "Hw". iExists ptr. iFrame. by rewrite val_to_of_loc.
    - iDestruct "H" as "[%Hnull Hw]". rewrite val_to_of_loc in Hnull. injection Hnull as ->.
      rewrite decide_True; last done.
      iApply (attr_filter_from _ _ _ err after with "Hmatch Hclear Hw").
      iSplit.
      + iIntros (Hmiss) "Hw". iExists (Raised err),after. iSplit; first done.
        iFrame "Hp Hq". iSplit.
        { iPureIntro. rewrite /optional_lookup Hdirect. by apply LookupError. }
        iFrame "Hw". iPureIntro. apply val_to_of_loc.
      + iIntros (final Hmiss Hrelease) "Hw". iExists (Returned None),final. iSplit; first done.
        iFrame "Hp Hq". iSplit.
        { iPureIntro. rewrite /optional_lookup Hdirect. by eapply MissingError; eassumption. }
        iFrame "Hw". iPureIntro. apply val_to_of_loc.
  Qed.

  Theorem wp_optional_attr_custom_api e api :
    fntbl_entry api (optional_attribute e) -∗ attr_checks e -∗ attr_dispatch e -∗
    attr_matches model runtime e -∗ clear_spec runtime (clear_missing model) (oa_clear e) -∗
    optional_spec model runtime receiver owned unicode Attribute api.
  Proof.
    iIntros "#Hapi #Hchecks #Hdispatch #Hmatch #Hclear !>" (p q slot x name w Hname)
      "Hp Hq Hw Hslot".
    iDestruct ("Hdispatch" $! p q x name w with "[] Hp Hq Hw") as "[%Hdirect H]"; first done.
    iDestruct "H" as (t target Hcustom) "[Hheader Hget]".
    iPoseProof (wp_PyObject_GetOptionalAttr_custom e api p q t slot target
      (public p q x name w) Hcustom with "Hapi Hchecks Hheader Hslot [Hget]") as "H".
    { iIntros "Hheader". by iApply (attr_slot_checked _ _ _ _ _ _ _ Hdirect
        with "Hmatch Hclear (Hget Hheader)"). }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (ptr) "[Hslot H]". iDestruct "H" as (out after) "[Hz Hpost]".
    iExists out,after,ptr. by iFrame.
  Qed.
End API.
