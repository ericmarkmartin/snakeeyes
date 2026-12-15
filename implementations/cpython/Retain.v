From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import Fields ReferenceCode Increment ReferenceWrappers IndexStrong.

Local Open Scope Z_scope.

Section Retain.
  Context `{!refinedcG Σ}.

  (* Connect an abstract reference to the change in the low word.
     The logical ownership update only runs after the physical increment.
     At saturation it must work even when the implementation skips the store. *)
  Definition can_retain p (Q : iProp Σ) : iProp Σ :=
    (∃ n, ⌜0 < n⌝ ∗ low_count p n ∗ (low_count p (incremented n) ={⊤}=∗ Q))%I.

  Lemma can_retain_mono p Q Q' :
    can_retain p Q -∗ (Q -∗ Q') -∗ can_retain p Q'.
  Proof.
    iIntros "Hcount Hnext". iDestruct "Hcount" as (n Hpos) "[Hcount Hclose]".
    iExists n. iFrame "Hcount". iSplit; first done. iIntros "Hcount".
    iMod ("Hclose" with "Hcount") as "HQ". iModIntro. by iApply "Hnext".
  Qed.

  Lemma wp_retain inc p Q :
    fntbl_entry inc impl_Py_INCREF -∗ can_retain p Q -∗
    WP call_ptr inc p {{ _, Q }}.
  Proof.
    iIntros "Hfn Hcount". iDestruct "Hcount" as (n Hpos) "[Hcount Hclose]".
    iApply wp_fupd. iPoseProof (wp_Py_INCREF inc p n with "Hfn Hcount") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hcount". by iApply "Hclose".
  Qed.

  Lemma wp_Py_XINCREF api inc v p Q :
    val_to_loc v = Some p ->
    fntbl_entry api (impl_Py_XINCREF inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    (if decide (p = NULL_loc) then Q else can_retain p Q) -∗
    WP Call (Val api) [Val v] {{ _, Q }}.
  Proof.
    iIntros (Hv) "Hfn Hinc Hcount". destruct (decide (p = NULL_loc)) as [->|Hne].
    - iApply (wp_nullable_reference _ _ _ _ _ Hv with "Hfn []").
      + iApply wp_if_precond_null.
      + by rewrite decide_True.
    - iAssert (loc_in_bounds p 0) as "#Hp".
      { iDestruct "Hcount" as (n _) "[[#Hbounds _] _]".
        iApply (loc_in_bounds_shorten with "Hbounds"). lia. }
      iApply (wp_nullable_reference _ _ _ _ _ Hv with "Hfn []").
      { by iApply wp_if_precond_alloc. }
      rewrite decide_False; last done.
      destruct (val_of_to_loc _ _ Hv) as [->|[-> ->]]; last contradiction.
      by iApply (wp_retain with "Hinc Hcount").
  Qed.

  Context {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned_ref : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.

  Definition argument_counts : iProp Σ :=
    (□ ∀ p o w err, ⌜p.2 <> 0⌝ -∗ receiver p o -∗ runtime w err -∗
      can_retain p (receiver p o ∗ owned_ref p o ∗ runtime w err))%I.

  Definition borrowed_counts : iProp Σ :=
    (□ ∀ w o err, ⌜live w o⌝ -∗ ⌜(address w o).2 <> 0⌝ -∗ runtime w err -∗
      can_retain (address w o) (owned_ref (address w o) o ∗ runtime w err))%I.

  Lemma retain_argument p o w err :
    argument_counts -∗ live_argument receiver p (Some o) -∗ runtime w err -∗
    can_retain p (live_argument receiver p (Some o) ∗
      optional_ref owned_ref (Some o) (val_of_loc p) ∗ runtime w err).
  Proof.
    iIntros "#Hcounts [%Hnz Hp] Hw".
    iPoseProof ("Hcounts" $! p o w err with "[] Hp Hw") as "Hcount"; first done.
    iApply (can_retain_mono with "Hcount"). iIntros "(Hp & Href & Hw)".
    iFrame "Hp Hw". iSplit; first done. iExists p. iFrame. by rewrite val_to_of_loc.
  Qed.

  Lemma wp_Py_IncRef api xinc inc :
    fntbl_entry api (impl_Py_IncRef xinc) -∗ fntbl_entry xinc (impl_Py_XINCREF inc) -∗
    fntbl_entry inc impl_Py_INCREF -∗ argument_counts -∗ incref_spec runtime receiver owned_ref api.
  Proof.
    iIntros "#Hfn #Hxinc #Hinc #Hcounts !>" (p obj w err) "Hp Hw".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc p) with "Hfn").
    iApply (wp_Py_XINCREF _ _ _ _ _ (val_to_of_loc p) with "Hxinc Hinc").
    destruct obj as [o|].
    - iDestruct "Hp" as "[%Hnz Hp]". rewrite decide_False; last by intros ->.
      by iApply (retain_argument with "Hcounts [$Hp] Hw").
    - iDestruct "Hp" as %->. rewrite decide_True; last done.
      iFrame "Hw". by rewrite /optional_ref val_to_of_loc.
  Qed.

  Lemma wp__Py_IncRef api inc p o w err :
    fntbl_entry api (impl__Py_IncRef inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    argument_counts -∗ live_argument receiver p (Some o) -∗ runtime w err -∗
    WP call_ptr api p {{ _, live_argument receiver p (Some o) ∗
      optional_ref owned_ref (Some o) (val_of_loc p) ∗ runtime w err }}.
  Proof.
    iIntros "Hapi Hinc Hcounts Hp Hw".
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc p) with "Hapi").
    iApply (wp_retain with "Hinc"). by iApply (retain_argument with "Hcounts Hp Hw").
  Qed.

  Lemma wp_Py_NewRef api helper inc :
    fntbl_entry api (impl_Py_NewRef helper) -∗ fntbl_entry helper (impl__Py_NewRef inc) -∗
    fntbl_entry inc impl_Py_INCREF -∗ argument_counts -∗ newref_spec runtime receiver owned_ref api.
  Proof.
    iIntros "#Hfn #Hhelper #Hinc #Hcounts !>" (p o w err) "Hp Hw".
    iApply (wp_reference_export _ _ _ _ _ (val_to_of_loc p) with "Hfn").
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc p) with "Hhelper").
    iApply (wp_retain with "Hinc").
    iPoseProof (retain_argument with "Hcounts Hp Hw") as "Hcount".
    iApply (can_retain_mono with "Hcount"). iIntros "$". by rewrite val_to_of_loc.
  Qed.

  Lemma wp_Py_XNewRef api helper xinc inc :
    fntbl_entry api (impl_Py_XNewRef helper) -∗ fntbl_entry helper (impl__Py_XNewRef xinc) -∗
    fntbl_entry xinc (impl_Py_XINCREF inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    borrowed_counts -∗ xnewref_spec runtime owned_ref live address api.
  Proof.
    iIntros "#Hfn #Hhelper #Hxinc #Hinc #Hcounts !>" (v obj w err Hlive) "Hw".
    destruct obj as [o|].
    - destruct Hlive as (Hlive & Hv & Hnz).
      iApply (wp_reference_export _ _ _ _ _ Hv with "Hfn").
      iApply (wp_reference_inline _ _ _ _ _ Hv with "Hhelper").
      iApply (wp_Py_XINCREF _ _ _ _ _ Hv with "Hxinc Hinc").
      rewrite decide_False; last by intros Heq; rewrite Heq in Hnz.
      iPoseProof ("Hcounts" $! w o err with "[] [] Hw") as "Hcount"; try done.
      iApply (can_retain_mono with "Hcount"). iIntros "[Href Hw]".
      iFrame "Hw". iSplit; first done. iExists (address w o). by iFrame.
    - iApply (wp_reference_export _ _ _ _ _ Hlive with "Hfn").
      iApply (wp_reference_inline _ _ _ _ _ Hlive with "Hhelper").
      iApply (wp_Py_XINCREF _ _ _ _ _ Hlive with "Hxinc Hinc").
      rewrite decide_True; last done. by iFrame.
  Qed.

  (* Discharge the internal promotion required by list_get_item_ref. *)
  Lemma wp__Py_NewRef helper inc :
    fntbl_entry helper (impl__Py_NewRef inc) -∗ fntbl_entry inc impl_Py_INCREF -∗
    borrowed_counts -∗ retain_item runtime owned_ref live address helper.
  Proof.
    iIntros "#Hhelper #Hinc #Hcounts !>" (w x Hlive) "Hw".
    destruct Hlive as (Hlive & Hv & Hnz).
    iApply (wp_reference_inline _ _ _ _ _ Hv with "Hhelper"). iApply (wp_retain with "Hinc").
    iPoseProof ("Hcounts" $! w x None with "[] [] Hw") as "Hcount"; try done.
    iApply (can_retain_mono with "Hcount"). by iIntros "$".
  Qed.
End Retain.
