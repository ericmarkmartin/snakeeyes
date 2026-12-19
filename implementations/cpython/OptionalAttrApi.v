From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ExceptionFilter Lookup FilteredLookup.
From SnakeEyes.CAPI Require Import Reference Lookup.
From SnakeEyes.CPython Require Import OptionalAttrFrame OptionalAttrRoute OptionalAttrExit
  OptionalAttr OptionalAttrIndicator.

Local Open Scope Z_scope.

Section Attribute.
  Context `{!refinedcG Σ}.
  Context {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Local Notation hit := (optional_ref owned).
  Local Notation post := (optional_post model runtime receiver owned Attribute).
  Local Notation action x n := (catch_missing (is_missing model Attribute)
    (clear_missing model) (get model Attribute x n)).

  (* An implementation still owes the actual dictionary and
     descriptor walk under suppress=1. It returns only a pointer.
     The public C status and output slot are handled here. *)
  Definition attr_walk e p q x name w :=
    (WP attr_dict e p q {{ v, ∃ out after ptr,
      ⌜v = val_of_loc ptr ∧ action x name w out after⌝ ∗ wp_if_precond ptr ∗
      receiver p x ∗ receiver q name ∗
      hit (encode_result id None out).1 v ∗ runtime after (pending out) }})%I.

  Definition attr_walker e :=
    (□ ∀ p q x name w, ⌜unicode w name⌝ -∗ receiver p x -∗ receiver q name -∗ runtime w None -∗
      ⌜direct_lookup model Attribute w x = None⌝ ∗ ∃ t,
        attr_header p q t (oa_generic e) ∗
        (attr_header p q t (oa_generic e) -∗ attr_walk e p q x name w))%I.

  Definition attr_public p q x name w ptr v :=
    (∃ out after, ⌜val_to_Z v i32 = Some (optional_status out)⌝ ∗
      post p q x name w out after (val_of_loc ptr))%I.

  Lemma attr_absent e p q x name w out after ptr :
    optional_lookup model Attribute x name w out after ->
    (encode_result id None out).1 = None ->
    attr_probe runtime e -∗ receiver p x -∗ receiver q name -∗
    hit None (val_of_loc ptr) -∗ runtime after (pending out) -∗
    attr_outcome e ptr (attr_public p q x name w ptr).
  Proof.
    iIntros (Hread Hnull) "#Hprobe Hp Hq %Hptr Hw".
    rewrite val_to_of_loc in Hptr. injection Hptr as ->.
    iSplitR; first iApply wp_if_precond_null. rewrite decide_True; last done.
    iApply (wp_wand with "(Hprobe Hw)"). iIntros (v) "H".
    iDestruct "H" as (err Hv) "[Htest [%Hstatus Hw]]".
    iExists err. iSplit; first done. iFrame "Htest".
    iExists out,after. iSplit.
    { iPureIntro. by destruct out as [[y|]|exc]. }
    iFrame "Hp Hq". iSplit; first done. destruct out; last by iFrame; iPureIntro; apply val_to_of_loc.
    rewrite /= in Hnull. subst. by iFrame; iPureIntro; apply val_to_of_loc.
  Qed.

  Lemma attr_walk_checked e p q x name w :
    direct_lookup model Attribute w x = None ->
    attr_probe runtime e -∗ attr_walk e p q x name w -∗
    attr_generic e p q (attr_public p q x name w).
  Proof.
    iIntros (Hslot) "#Hprobe Hget".
    iApply (wp_wand with "Hget"). iIntros (v) "H".
    iDestruct "H" as (out after ptr [-> Haction]) "(Htest & Hp & Hq & Href & Hw)".
    have Hread := proj2 (optional_slot model Attribute x name w out after Hslot) Haction.
    iExists ptr. iSplit; first done.
    destruct out as [[y|]|exc].
    - iDestruct "Href" as (l [Hl Hnz]) "Href". rewrite val_to_of_loc in Hl.
      injection Hl as <-. iFrame "Htest".
      rewrite decide_False; last by intros H; rewrite H in Hnz.
      iExists (Returned (Some y)),after. iSplit; first done.
      iFrame "Hp Hq". iSplit; first done. iFrame "Hw".
      iExists ptr. iFrame. by rewrite val_to_of_loc.
    - by iApply (attr_absent _ _ _ _ _ _ _ _ _ Hread eq_refl with "Hprobe Hp Hq Href Hw").
    - by iApply (attr_absent _ _ _ _ _ _ _ _ _ Hread eq_refl with "Hprobe Hp Hq Href Hw").
  Qed.

  Theorem wp_optional_attr_api e api :
    fntbl_entry api (optional_attribute e) -∗ attr_checks e -∗
    attr_walker e -∗ attr_probe runtime e -∗
    optional_spec model runtime receiver owned unicode Attribute api.
  Proof.
    iIntros "#Hapi #Hchecks #Hwalk #Hprobe !>" (p q slot x name w Hname) "Hp Hq Hw Hslot".
    iDestruct ("Hwalk" $! p q x name w with "[] Hp Hq Hw") as "[%Hslot H]"; first done.
    iDestruct "H" as (t) "[Hheader Hget]".
    iPoseProof (wp_PyObject_GetOptionalAttr_generic e api p q t slot
      (attr_public p q x name w) with "Hapi Hchecks Hheader Hslot [Hget]") as "H".
    { iIntros "Hheader". by iApply (attr_walk_checked _ _ _ _ _ _ Hslot
        with "Hprobe (Hget Hheader)"). }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (ptr) "[Hslot H]". iDestruct "H" as (out after) "[Hz Hpost]".
    iExists out,after,ptr. by iFrame.
  Qed.
End Attribute.
