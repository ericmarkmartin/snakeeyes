From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime ReferenceWrappers Release ReleaseCode CountWord Immortal Decrement.

Local Open Scope Z_scope.
Section Drop.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable rows : sequence_world Id -> iProp Σ.
  Local Notation runtime := (list_runtime_rows γ η ptr outside resident reserve rows).
  Local Notation count := (external_count (λ _, outside)).
  Implicit Types (w : sequence_world Id) (x y : Id).

  (* Only the zero-count continuation receives this state. The dying
     object's count has been separated from the rest of the heap, and
     the root consumed by the decrement is already gone. *)
  Definition dying x w err : iProp Σ :=
    (∃ roots pool d, ⌜object_at (sequence_heap w) x d⌝ ∗
      ⌜x ∉ roots⌝ ∗ ⌜count (sequence_heap w) x = 0%nat⌝ ∗ ⌜residents_live resident w⌝ ∗
      sequence_store γ η w roots ∗ other_counts ptr (λ _, outside) (sequence_heap w) roots x ∗
      rows w ∗ reserve pool err ∗ full_count (ptr x) 0 1)%I.

  Lemma dying_unreferenced x w err y d :
    object_at (sequence_heap w) y d -> dying x w err -∗ ⌜~ strong_edge d x⌝.
  Proof.
    iIntros (Hy) "H". iDestruct "H" as (roots pool obj _ _ Hzero) "_".
    iPureIntro. intros Hedge.
    have Hin : x ∈ graph_incoming (sequence_heap w)
      by apply graph_incoming_spec; exists y, d.
    rewrite elem_of_multiplicity in Hin. rewrite /external_count in Hzero. lia.
  Qed.

  Lemma dying_bounds x w err y :
    live (sequence_heap w) y -> dying x w err -∗ loc_in_bounds (ptr y) 0.
  Proof.
    iIntros ([d Hy]) "H". iDestruct "H" as (roots pool obj)
      "(_ & _ & _ & _ & _ & [Hothers _] & _ & _ & [Hb _])".
    destruct (decide (x = y)) as [->|Hne].
    - iApply (loc_in_bounds_shorten with "Hb"). lia.
    - have Hlookup : delete x (sequence_heap w) !! y = Some (Some d)
        by rewrite lookup_delete_ne.
      iDestruct (big_sepM_lookup _ _ _ _ Hlookup with "Hothers") as (n _) "[Hy _]".
      iApply (loc_in_bounds_shorten with "Hy"). lia.
  Qed.

  Definition xdecref_entries xdec dealloc : iProp Σ :=
    (∃ dec check, fntbl_entry xdec (impl_Py_XDECREF dec) ∗
      fntbl_entry dec (impl_Py_DECREF dealloc check) ∗
      fntbl_entry check impl_snakeeyes_immortal_bit)%I.

  Lemma wp_xdec_nonnull xdec dealloc p (Q : iProp Σ) :
    xdecref_entries xdec dealloc -∗ can_release dealloc p Q -∗
    WP call_ptr xdec p {{ _, Q }}.
  Proof.
    iIntros "Hentries Hrelease".
    iDestruct "Hentries" as (dec check) "(Hxdec & Hdec & Hcheck)".
    iAssert (loc_in_bounds p 0) as "#Hbounds".
    { iDestruct "Hrelease" as (n q _) "[[#Hb _] _]".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc p) with "Hxdec []").
    { by iApply wp_if_precond_alloc. }
    iDestruct (loc_in_bounds_ptr_in_range with "Hbounds") as %[Hlow _].
    change (1 ≤ p.2) in Hlow.
    rewrite decide_False; last by intros Hnull; rewrite Hnull in Hlow.
    by iApply (release_nonnull with "Hdec Hcheck Hrelease").
  Qed.

  (* The two cases share the caller's resources through additive
     conjunction. A one-shot deallocator can therefore receive any
     additional mutable fields required by a reentrant call. *)
  Lemma wp_drop_cont xdec dealloc x w err (Q : iProp Σ) :
    xdecref_entries xdec dealloc -∗ root γ x -∗ runtime w err -∗
    ((dying x w err -∗ WP call_ptr dealloc (ptr x) {{ _, Q }}) ∧
      (runtime w err -∗ Q)) -∗
    WP call_ptr xdec (ptr x) {{ _, Q }}.
  Proof.
    iIntros "Hentries Hroot Hw Hnext".
    iAssert (can_release dealloc (ptr x) Q) with "[Hroot Hw Hnext]" as "Hrelease".
    { iDestruct "Hw" as (roots pool Hr)
        "((%Hconsistent & Hstore & Hauth) & Hcounts & Hupper & Hrows & Hreserve)".
      iApply (counted_release_cont with "Hroot Hstore Hcounts Hupper"). iSplit.
      - iIntros (d Hd Hfree Hzero) "Hstore Hothers Hzero".
        iDestruct "Hnext" as "[Hdie _]". iApply "Hdie".
        iExists (roots ∖ {[+ x +]}), pool, d. rewrite /sequence_store. by iFrame.
      - iIntros "Hstore Hcounts Hupper". iDestruct "Hnext" as "[_ Hstay]".
        iApply "Hstay". iExists (roots ∖ {[+ x +]}), pool.
        rewrite /sequence_store. by iFrame. }
    by iApply (wp_xdec_nonnull with "Hentries Hrelease").
  Qed.
End Drop.
