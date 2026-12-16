From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime ListSetRelease
  ReferenceWrappers Release ReleaseCode Immortal Decrement.

Local Open Scope Z_scope.

Section Protected.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).

  Definition guarded_drop xdec : iProp Σ :=
    (∃ dec dealloc check,
      fntbl_entry xdec (impl_Py_XDECREF dec) ∗
      fntbl_entry dec (impl_Py_DECREF dealloc check) ∗
      fntbl_entry check impl_snakeeyes_immortal_bit)%I.

  Lemma release_guarded_entries effects xdec :
    list_release_entries token γ η ptr outside resident reserve effects xdec -∗
    guarded_drop xdec.
  Proof.
    iDestruct 1 as (dec dealloc check) "(Hx & Hd & Hi & _)".
    iExists dec, dealloc, check. by iFrame.
  Qed.

  (* The proof that finalization is impossible can share a resource
     with the ordinary return. A second root, for instance, is still
     valid in the root multiset after the decrement. *)
  Lemma guarded_can_release dealloc x w err (R : iProp Σ) :
    root γ x -∗ runtime w err -∗
    ((∀ roots, ⌜x ∉ roots⌝ -∗ ⌜external_count (λ _, outside) (sequence_heap w) x = 0%nat⌝ -∗
       object_store γ (sequence_heap w) roots -∗ False) ∧ R) -∗
    can_release dealloc (ptr x) (runtime w err ∗ R).
  Proof.
    iIntros "Hroot Hw Hguard".
    iDestruct "Hw" as (roots pool Hr)
      "((%Hconsistent & Hstore & Hauth) & Hcounts & Hupper & Hrows & Hreserve)".
    iApply (counted_release_cont with "Hroot Hstore Hcounts Hupper"). iSplit.
    - iIntros (d _ Hfree Hzero) "Hstore". iExFalso.
      iDestruct "Hguard" as "[Hguard _]". by iApply ("Hguard" with "[] [] Hstore").
    - iIntros "Hstore Hcounts Hupper". iDestruct "Hguard" as "[_ $]".
      iExists (roots ∖ {[+ x +]}), pool.
      rewrite /sequence_store. by iFrame.
  Qed.

  Definition guarded_decrement dec : iProp Σ :=
    (∃ dealloc check, fntbl_entry dec (impl_Py_DECREF dealloc check) ∗
       fntbl_entry check impl_snakeeyes_immortal_bit)%I.

  (* list_extend_lock_held calls the non-null form of Py_DECREF. A
     caller's root or a protected resident keeps the iterable alive. *)
  Lemma wp_guarded_decrement dec x w err :
    (resident x -> (0 < outside x)%nat) ->
    guarded_decrement dec -∗ root γ x -∗ runtime w err -∗ receiver (ptr x) x -∗
    WP call_ptr dec (ptr x) {{ _, runtime w err ∗ receiver (ptr x) x }}.
  Proof.
    iIntros (Hlive) "Hentries Hroot Hw Hp".
    iDestruct "Hentries" as (dealloc check) "[Hdec Hcheck]".
    iApply (release_nonnull with "Hdec Hcheck").
    iApply (guarded_can_release with "Hroot Hw"). iSplit; last done.
    iIntros (roots Hfree Hzero) "Hstore".
    iDestruct "Hp" as "[_ [Hkeep|%Hr]]".
    - iDestruct (root_present with "Hstore Hkeep") as %Hx. contradiction.
    - rewrite /external_count in Hzero. specialize (Hlive Hr). lia.
  Qed.

  Lemma wp_guarded_drop_with xdec x w err (R : iProp Σ) :
    guarded_drop xdec -∗ root γ x -∗ runtime w err -∗
    ((∀ roots, ⌜x ∉ roots⌝ -∗ ⌜external_count (λ _, outside) (sequence_heap w) x = 0%nat⌝ -∗
       object_store γ (sequence_heap w) roots -∗ False) ∧ R) -∗
    WP call_ptr xdec (ptr x) {{ _, runtime w err ∗ R }}.
  Proof.
    iIntros "Hentries Hroot Hw Hguard".
    iDestruct "Hentries" as (dec dealloc check) "(Hxdec & Hdec & Hcheck)".
    iPoseProof (guarded_can_release dealloc x w err R
      with "Hroot Hw Hguard") as "Hrelease".
    iAssert (loc_in_bounds (ptr x) 0) as "#Hbounds".
    { iDestruct "Hrelease" as (n q _) "[[#Hb _] _]".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc (ptr x)) with "Hxdec []").
    { by iApply wp_if_precond_alloc. }
    iDestruct (loc_in_bounds_ptr_in_range with "Hbounds") as %[Hlow _].
    change (1 ≤ (ptr x).2) in Hlow.
    rewrite decide_False; last by intros Hnull; rewrite Hnull in Hlow.
    by iApply (release_nonnull with "Hdec Hcheck Hrelease").
  Qed.

  (* A remaining graph edge or an unmodeled owner prevents the last
     reference case. Only this object's count needs to be positive. *)
  Lemma wp_guarded_drop xdec x w err :
    (0 < external_count (λ _, outside) (sequence_heap w) x)%nat ->
    guarded_drop xdec -∗ root γ x -∗ runtime w err -∗
    WP call_ptr xdec (ptr x) {{ _, runtime w err }}.
  Proof.
    iIntros (Hpos) "Hentries Hroot Hw".
    iPoseProof (wp_guarded_drop_with xdec x w err emp
      with "Hentries Hroot Hw []") as "Hrun".
    { iSplit; last done. iIntros (roots Hfree Hzero). lia. }
    iApply (wp_wand with "Hrun"). by iIntros (v) "[$ _]".
  Qed.

  Lemma wp_guarded_drop_rooted xdec x w err :
    guarded_drop xdec -∗ root γ x -∗ runtime w err -∗ root γ x -∗
    WP call_ptr xdec (ptr x) {{ _, runtime w err ∗ root γ x }}.
  Proof.
    iIntros "Hentries Hroot Hw Hkeep".
    iApply (wp_guarded_drop_with with "Hentries Hroot Hw"). iSplit; last done.
    iIntros (roots Hfree _) "Hstore".
    iDestruct (root_present with "Hstore Hkeep") as %Hx. contradiction.
  Qed.
End Protected.
