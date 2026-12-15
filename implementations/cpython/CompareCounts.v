From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts CountedIdentity
  ReleaseCode Release SizeDispatch TruthDispatch TypeChecks CompareFrame CompareIdentity CompareTruth.

Section Counts.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Local Notation heap := (object_heap Id).
  Variable state : heap -> option E -> iProp Σ.
  Local Notation owned := (counted_owned γ ptr).
  Local Notation runtime := (release_runtime γ ptr outside state).

  (* Both receivers can be strong roots of the same object. The
     upper header words rule out address aliasing of distinct ids. *)
  Lemma counted_compare_identity (model : comparison_model heap Id E) :
    (forall x y, identical model x y = bool_decide (x = y)) ->
    ⊢ compare_identity model runtime owned.
  Proof.
    intros Hid. iIntros "!>" (p q x y h). iSplit.
    - iIntros "!> ([-> Hx] & _ & Hw)".
      iDestruct "Hw" as (roots) "(Hstore & Hcounts & _)".
      iDestruct (root_live with "Hstore Hx") as %Hx.
      by iApply (counted_alive with "Hcounts").
    - iSplit.
      + iIntros "!> (_ & [-> Hy] & Hw)".
        iDestruct "Hw" as (roots) "(Hstore & Hcounts & _)".
        iDestruct (root_live with "Hstore Hy") as %Hy.
        by iApply (counted_alive with "Hcounts").
      + iIntros "([-> Hx] & [-> Hy] & Hw)".
        iDestruct "Hw" as (roots) "(Hstore & _ & Hupper & _)".
        iDestruct (root_live with "Hstore Hx") as %Hx.
        iDestruct (root_live with "Hstore Hy") as %Hy.
        iDestruct (separate_headers _ _ _ _ Hx Hy with "Hupper") as %Hsep.
        iPureIntro. rewrite Hid. apply bool_decide_ext. split; [by intros ->|done].
  Qed.

  Variable truth : Id -> effect heap bool E.
  Variable true_id bool_id : Id.
  Variable env : bool_symbols.

  (* The remaining object layout supplies the ob_type word and the
     relation between the bool class and the abstract truth action.
     The count cells supply pointer validity and address separation. *)
  Definition counted_bool_fields : iProp Σ :=
    ((□ ∀ h, state h None -∗ ⌜live h true_id ∧ live h bool_id⌝) ∗
      (□ ∀ h z, ⌜live h z⌝ -∗ state h None -∗ ∃ cls,
        ⌜live h cls ∧ (cls = bool_id ->
          truth z h (Returned (bool_decide (z = true_id))) h)⌝ ∗
        object_type (ptr z) (ptr cls) ∗
        (object_type (ptr z) (ptr cls) -∗ state h None)))%I.

  Lemma counted_cb_heap :
    cb_true env = ptr true_id -> cb_bool env = ptr bool_id ->
    counted_bool_fields -∗ cb_heap truth runtime owned env.
  Proof.
    iIntros (Htrue Hbool) "[#Hglobals #Hfield] !>". iIntros (p z h). rewrite Htrue Hbool.
    iSplit.
    - iIntros "!> [[-> Hz] Hw]".
      iDestruct "Hw" as (roots) "(Hstore & Hcounts & _)".
      iDestruct (root_live with "Hstore Hz") as %Hz.
      by iApply (counted_alive with "Hcounts").
    - iSplit.
      + iIntros "!> [_ Hw]".
        iDestruct "Hw" as (roots) "(_ & Hcounts & _ & Hstate)".
        iDestruct ("Hglobals" with "Hstate") as %[Hlive _].
        by iApply (counted_alive _ _ _ _ _ Hlive with "Hcounts").
      + iIntros "[[-> Hz] Hw]".
        iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Hstate)".
        iDestruct (root_live with "Hstore Hz") as %Hz.
        iDestruct ("Hglobals" with "Hstate") as %[Ht Hb].
        iDestruct ("Hfield" $! h z with "[] Hstate") as (cls [Hcls Htruth]) "[Htype Hclose]"; first done.
        iDestruct (separate_headers _ _ _ _ Hz Ht with "Hupper") as %Hsep.
        iDestruct (separate_headers _ _ _ _ Hcls Hb with "Hupper") as %Htype.
        iExists (ptr cls), (physical_counts ptr outside h roots).
        iFrame "Htype Hcounts". iSplit.
        { iIntros "!> Hcounts". by iApply (counted_alive _ _ _ _ _ Hcls with "Hcounts"). }
        iSplit.
        { iIntros "!> Hcounts". by iApply (counted_alive _ _ _ _ _ Hb with "Hcounts"). }
        iSplit.
        { iPureIntro. rewrite /same_type bool_decide_eq_true. intros Heq.
          specialize (Htruth (Htype Heq)).
          have Haddr : bool_decide (z = true_id) = bool_decide ((ptr z).2 = (ptr true_id).2).
          { apply bool_decide_ext. split; [by intros ->|done]. }
          by rewrite -Haddr. }
        iIntros "Htype Hcounts". iSplitL "Hz"; first by iFrame.
        iExists roots. iFrame. by iApply "Hclose".
  Qed.

  Variable finalize : Id -> option E -> heap -> heap -> Prop.

  Lemma counted_cb_drop dealloc check :
    fntbl_entry (cb_decref env) (impl_Py_DECREF dealloc check) -∗
    fntbl_entry check impl_snakeeyes_immortal_bit -∗
    deallocate_last γ ptr outside state finalize dealloc -∗
    cb_drop (released outside finalize) runtime owned env.
  Proof.
    iIntros "#Hdec #Htest #Hfree !>" (p x h err) "Hroot Hw".
    iApply (release_nonnull with "Hdec Htest [Hroot Hw]").
    iApply (counted_release_one with "[] Hroot Hw").
    iIntros (roots d). by iApply "Hfree".
  Qed.
End Counts.
