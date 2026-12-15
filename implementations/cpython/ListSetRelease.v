From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime Immortal Decrement Release ReleaseCode.

Local Open Scope Z_scope.

Section ListRelease.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Section Rows.
  Variable rows : sequence_world Id -> iProp Σ.
  Local Notation runtime := (list_runtime_rows γ η ptr outside resident reserve rows).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).

  Lemma rows_root_optional w err x :
    root γ x -∗ runtime w err -∗ optional_ref owned (Some x) (val_of_loc (ptr x)) ∗ runtime w err.
  Proof.
    iIntros "Hx Hw". iAssert (⌜(ptr x).2 ≠ 0⌝)%I as %Hnz.
    { iDestruct "Hw" as (roots pool _) "(Hseq & Hcounts & _)".
      iDestruct (sequence_root_live with "Hseq Hx") as %Hlive.
      iDestruct (expose_count _ _ _ _ _ Hlive with "Hcounts") as (k _) "[[Hb _] _]".
      iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _].
      iPureIntro. change (1 ≤ (ptr x).2) in Hlo. lia. }
    iFrame "Hw". iExists (ptr x). rewrite val_to_of_loc. by iFrame.
  Qed.

  (* At the instant the count reaches zero, the current list rows
     belong to the deallocator. It may reenter the runtime and modify
     them, including the receiver, subject to the release relation. *)
  Definition rows_finalizer dealloc : iProp Σ :=
    (□ ∀ x w roots pool err d, ⌜object_at (sequence_heap w) x d⌝ -∗
       ⌜x ∉ roots⌝ -∗ ⌜external_count (λ _, outside) (sequence_heap w) x = 0%nat⌝ -∗
       ⌜residents_live resident w⌝ -∗ sequence_store γ η w roots -∗
       other_counts ptr (λ _, outside) (sequence_heap w) roots x -∗
       rows w -∗ reserve pool err -∗ full_count (ptr x) 0 1 -∗
       WP call_ptr dealloc (ptr x) {{ _, ∃ after,
         ⌜on_item_release effects x w after⌝ ∗ runtime after err }})%I.

  Lemma rows_finalizer_protected dealloc :
    (∀ x, (0 < outside x)%nat) -> ⊢ rows_finalizer dealloc.
  Proof.
    intros Houtside. iIntros "!>" (x w roots pool err d _ _ Hext) "_".
    rewrite /external_count in Hext. have := Houtside x. lia.
  Qed.

  Lemma rows_release_counts dealloc :
    (∀ x w, on_item_release effects x w w) -> rows_finalizer dealloc -∗
    release_counts runtime owned release dealloc.
  Proof.
    intros Hsame. iIntros "#Hfree !>" (p x w err _) "[-> Hroot] Hw".
    iDestruct "Hw" as (roots pool Hr)
      "((%Hconsistent & Hstore & Hauth) & Hcounts & Hupper & Hrows & Hreserve)".
    iApply (counted_release_cont with "Hroot Hstore Hcounts Hupper"). iSplit.
    - iIntros (d Hx Hnone Hext) "Hstore Hothers Hzero".
      iApply ("Hfree" $! x w _ pool err d with "[] [] [] [] [Hstore Hauth] Hothers Hrows Hreserve Hzero");
        try done. by iFrame.
    - iIntros "Hstore Hcounts Hupper". iExists w.
      iSplit; first by iPureIntro; apply Hsame.
      iExists (roots ∖ {[+ x +]}), pool. rewrite /sequence_store. by iFrame.
  Qed.

  Definition rows_release_entries xdec : iProp Σ :=
    (∃ dec dealloc check,
      fntbl_entry xdec (impl_Py_XDECREF dec) ∗
      fntbl_entry dec (impl_Py_DECREF dealloc check) ∗
      fntbl_entry check impl_snakeeyes_immortal_bit ∗ rows_finalizer dealloc)%I.

  Lemma wp_rows_release xdec :
    (∀ x w, on_item_release effects x w w) -> rows_release_entries xdec -∗
    decref_spec runtime owned release xdec.
  Proof.
    iIntros (Hsame) "Hentries".
    iDestruct "Hentries" as (dec dealloc check) "(Hxdec & Hdec & Htest & Hfree)".
    iApply (wp_Py_XDECREF with "Hxdec Hdec Htest [Hfree]").
    by iApply (rows_release_counts with "Hfree").
  Qed.
  End Rows.

  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).

  Local Notation public := (list_rows token γ η ptr).

  Lemma list_root_optional w err x :
    root γ x -∗ runtime w err -∗ optional_ref owned (Some x) (val_of_loc (ptr x)) ∗ runtime w err.
  Proof. exact (rows_root_optional public w err x). Qed.

  Definition list_finalizer dealloc := rows_finalizer public dealloc.

  Lemma list_finalizer_protected dealloc :
    (∀ x, (0 < outside x)%nat) -> ⊢ list_finalizer dealloc.
  Proof. exact (rows_finalizer_protected public dealloc). Qed.

  Lemma list_release_counts dealloc :
    (∀ x w, on_item_release effects x w w) -> list_finalizer dealloc -∗
    release_counts runtime owned release dealloc.
  Proof. exact (rows_release_counts public dealloc). Qed.

  Definition list_release_entries xdec := rows_release_entries public xdec.

  Lemma wp_list_release xdec :
    (∀ x w, on_item_release effects x w w) -> list_release_entries xdec -∗
    decref_spec runtime owned release xdec.
  Proof. exact (wp_rows_release public xdec). Qed.
End ListRelease.
