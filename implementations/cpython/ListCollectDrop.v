From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReservePool ReferenceCounts ReleaseCounts
  ListRows ListRuntime ListSetRelease ListDeleteRelease Increment CountWord
  ReleaseCode Immortal Decrement Release.

Local Open Scope Z_scope.

Section Cleanup.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Implicit Types (w : sequence_world Id) (x y : Id) (header : sequence_header Id)
    (xs ys : list Id) (roots : gmultiset Id).

  Variable effects : sequence_effects Id loc.


  Definition collect_cleanup dec :=
    (∃ dealloc check, fntbl_entry dec (impl_Py_DECREF dealloc check) ∗
      fntbl_entry check impl_snakeeyes_immortal_bit ∗
      list_finalizer token γ η ptr outside resident reserve effects dealloc)%I.

  (* None may occur among the copied elements. The saturated low-word
     share can coexist with the runtime counts. Borrow the other four
     bytes from that same graph while executing Py_DECREF. *)
  Lemma wp_collect_none dec none w :
    live (sequence_heap w) none ->
    guarded_decrement dec -∗ low_count (ptr none) (max_int u32) -∗ runtime w None -∗
    WP call_ptr dec (ptr none) {{ _, low_count (ptr none) (max_int u32) ∗ runtime w None }}.
  Proof.
    iIntros ([record Hnone]) "Hdec Hlo Hw".
    iDestruct "Hdec" as (dealloc check) "[Hdec Htest]".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    iDestruct (big_sepM_lookup_acc _ _ _ _ Hnone with "Hupper") as "[Hhi Hrestore]".
    iDestruct (join_count with "Hlo Hhi") as (q _) "(Hcount & Hclose)".
    iApply (wp_decrement_bit _ _ _ _ (max_int u32) q with "Hdec Htest Hcount"); [done|done|].
    rewrite /release_next. change (immortal (max_int u32)) with true.
    iIntros "Hcount". iDestruct ("Hclose" $! (max_int u32) with "[] [] Hcount") as "[$ Hhi]";
      try done.
    iModIntro. iExists roots, pool. iFrame. iSplit; first done.
    by iApply "Hrestore".
  Qed.

  Lemma wp_collect_cancel dec x w err :
    (∀ z before, on_item_release effects z before before) ->
    collect_cleanup dec -∗ root γ x -∗ runtime w (Some err) -∗
    WP call_ptr dec (ptr x) {{ _, ∃ after,
      ⌜on_item_release effects x w after⌝ ∗ runtime after (Some err) }}.
  Proof.
    iIntros (Hsame) "Hentries Hroot Hw".
    iDestruct "Hentries" as (dealloc check) "(Hdec & Htest & Hfinal)".
    iAssert (⌜(ptr x).2 ≠ 0⌝)%I as %Hnz.
    { iDestruct (list_root_optional with "Hroot Hw") as "[Hp _]".
      iDestruct "Hp" as (p [_ Hnz]) "[%Heq _]". by subst p. }
    iPoseProof (list_release_counts token γ η ptr outside resident reserve effects
      dealloc Hsame with "Hfinal") as "#Hrelease".
    iApply (release_nonnull with "Hdec Htest").
    by iApply ("Hrelease" $! (ptr x) x w (Some err) with "[] [$Hroot] Hw").
  Qed.
End Cleanup.
