From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts CountedIdentity ReferenceCode
  Retain ReleaseCode Release RichFrame RichModel RichResult RichBoolean.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Local Notation heap := (object_heap Id).
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : heap -> Id -> nat.
  Variable state : heap -> option E -> iProp Σ.
  Variable model : comparison_model heap Id E.
  Variable env : rich_symbols.
  Local Notation runtime := (release_runtime γ ptr outside state).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation declined := (not_implemented model).

  Definition rd_resident : iProp Σ :=
    (□ ∀ h err, state h err -∗
      ⌜live h declined ∧ forall b, live h (truth_object model b)⌝)%I.

  Lemma counted_rd_singleton :
    (forall x, identical model x declined = bool_decide (x = declined)) ->
    rd_declined env = ptr declined ->
    rd_resident -∗ rd_singleton model runtime owned env.
  Proof.
    iIntros (Hid Hdeclined) "#Hglobals". rewrite /rd_singleton Hdeclined. iSplit.
    - iIntros "!>" (h err) "!> Hw".
      iDestruct "Hw" as (roots) "(_ & Hcounts & _ & Hstate)".
      iDestruct ("Hglobals" with "Hstate") as %[Hlive _].
      by iApply (counted_alive _ _ _ _ _ Hlive with "Hcounts").
    - iIntros "!>" (r z h). iSplit.
      + iIntros "!> [[-> Hz] Hw]".
        iDestruct "Hw" as (roots) "(Hstore & Hcounts & _)".
        iDestruct (root_live with "Hstore Hz") as %Hz.
        by iApply (counted_alive with "Hcounts").
      + iIntros "[[-> Hz] Hw]".
        iDestruct "Hw" as (roots) "(Hstore & _ & Hupper & Hstate)".
        iDestruct (root_live with "Hstore Hz") as %Hz.
        iDestruct ("Hglobals" with "Hstate") as %[Hlive _].
        iDestruct (separate_headers _ _ _ _ Hz Hlive with "Hupper") as %Hsep.
        iPureIntro. rewrite Hid. apply bool_decide_ext. split; [by intros ->|done].
  Qed.

  (* The fallback invokes the actual _Py_NewRef and Py_INCREF bodies.
     The increment can saturate, independently of logical ownership. *)
  Lemma counted_rd_retain inc :
    (forall b, rd_bool env b = ptr (truth_object model b)) ->
    fntbl_entry (rd_retain env) (impl__Py_NewRef inc) -∗
    fntbl_entry inc impl_Py_INCREF -∗ rd_resident -∗
    rd_retain_spec model runtime owned env.
  Proof.
    iIntros (Haddr) "#Hnew #Hinc #Hglobals !>". iIntros (b h) "Hw". rewrite Haddr.
    set x := truth_object model b.
    iAssert (⌜live h x ∧ (ptr x).2 ≠ 0⌝)%I as %[Hlive Hnz].
    { iDestruct "Hw" as (roots) "(_ & Hcounts & _ & Hstate)".
      iDestruct ("Hglobals" with "Hstate") as %[_ Hlive].
      iDestruct (counted_alive _ _ _ _ _ (Hlive b) with "Hcounts") as "[#Hb _]".
      iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
      rewrite /min_alloc_start in Hmin. iPureIntro. split; first apply Hlive. unfold x. lia. }
    iPoseProof (wp__Py_NewRef runtime owned live (λ _ : heap, ptr) _ _
      with "Hnew Hinc []") as "#Hretain".
    { iApply counted_borrows. }
    iApply (wp_wand with "(Hretain [] Hw)").
    - iPureIntro. split; first exact Hlive. by rewrite val_to_of_loc.
    - iIntros (v) "(-> & Href & $)". iExists (ptr x). iFrame. by rewrite val_to_of_loc.
  Qed.

  Variable slots : rich_slots heap Id E.
  Variable finalize : Id -> option E -> heap -> heap -> Prop.

  Lemma counted_rd_drop dealloc check :
    rd_discard slots = released outside finalize ->
    fntbl_entry (rd_drop env) (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    rd_drop_spec model slots runtime owned env.
  Proof.
    iIntros (Hrelease) "#Hdec #Htest #Hfree !>". iIntros (p z h _) "Hz Hw".
    rewrite Hrelease. iApply (release_nonnull with "Hdec Htest [Hz Hw]").
    iApply (counted_release_one with "[] Hz Hw").
    iIntros (roots d). by iApply "Hfree".
  Qed.
End Counts.
