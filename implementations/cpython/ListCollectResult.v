From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction Result SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReservePool ReferenceCounts ReleaseCounts
  ListRows ListRuntime ListSetRelease ListDeleteRelease Increment CountWord
  ListExtendMethod ListExtendTemporary ListExtendRows ListExtendAccess
  ListCollect ListCollectModel ListCollectDrop.

Local Open Scope Z_scope.

Section Result.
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



  Local Notation guard := (extension_guard γ outside resident).
  Local Notation extra := (extension_extra ptr).
  Local Notation cls := (family_class effects ListPayload).
  Local Notation fresh := (fresh_header effects ListPayload).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation cleanup := (collect_cleanup token γ η ptr outside resident reserve effects).

  Definition collect_result none is_list w y hy ys v :=
    (guard y ∗ extra is_list y hy ys ∗ low_count (ptr none) (max_int u32) ∗
      object_post runtime owned (list_materialized effects w ys) v)%I.

  Lemma collect_extension_status dec none is_list w x y hy ys v :
    let mid := copied effects w ListPayload x [] in
    live (sequence_heap w) none -> new_list_at effects w x ->
    (∀ z before, on_item_release effects z before before) ->
    cleanup dec -∗ low_count (ptr none) (max_int u32) -∗ root γ x -∗
    extended token γ η ptr outside resident reserve effects
      is_list y hy mid x fresh [] ys v -∗
    method_status (ptr none)
      (collect_status dec (ptr x) (collect_result none is_list w y hy ys)) v.
  Proof.
    iIntros (mid Hnone Hnew Hsame)
      "Hclean Hnone Hroot (Hguard & Hextra & Hout)".
    iDestruct "Hout" as "[(%Hbad & Herr)|(%Hgood & Hw)]".
    - destruct Hbad as [-> Hnonempty]. iDestruct "Herr" as (err Herr) "Hw".
      iLeft. iSplit; first done. iLeft. iSplit; first done.
      iPoseProof (wp_collect_cancel token γ η ptr outside resident reserve effects
        dec x mid err Hsame with "Hclean Hroot Hw") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (ignored) "Hreleased".
      iDestruct "Hreleased" as (after Hrelease) "Hw".
      rewrite /collect_result. iFrame "Hguard Hextra Hnone".
      iExists (Raised err), after. iSplit.
      { iPureIntro. right. by exists x. }
      iSplit; first by iPureIntro; apply val_to_of_loc. done.
    - destruct Hgood as [-> Hfit].
      iRight. iSplit; first done. iRight. iExists (ptr none). iSplit; first done.
      iAssert (loc_in_bounds (ptr none) 0) as "#Hnone_live".
      { iDestruct "Hnone" as "[#Hbound _]".
        iApply (loc_in_bounds_shorten with "Hbound"). lia. }
      iFrame "Hnone_live".
      iEval (rewrite /mid /copied put_again app_nil_l) in "Hw".
      have Hlive : live (sequence_heap (copied effects w ListPayload x ys)) none.
      { destruct Hnone as [d Hd]. have Hne : x ≠ none.
        { intros ->. destruct Hnew as [Hfresh _]. rewrite /object_at Hfresh in Hd. done. }
        exists d. by rewrite /copied /put_payload /object_at /= lookup_insert_ne. }
      iDestruct "Hclean" as (dealloc check) "(Hdec & Htest & _)".
      iPoseProof (wp_collect_none token γ η ptr outside resident reserve dec none
        (copied effects w ListPayload x ys) Hlive with "[Hdec Htest] Hnone Hw") as "Hrun".
      { iExists dealloc, check. by iFrame. }
      iApply (wp_wand with "Hrun"). iIntros (ignored) "[Hnone Hw]".
      rewrite /collect_result. iFrame "Hguard Hextra Hnone".
      iExists (Returned x), (copied effects w ListPayload x ys). iSplit; first done.
      by iApply (list_root_optional with "Hroot Hw").
  Qed.
End Result.
