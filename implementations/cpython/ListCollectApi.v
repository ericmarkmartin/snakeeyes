From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction Result SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference.
From SnakeEyes.CPython Require Import ReservePool ReferenceCounts ReleaseCounts
  ListRows ListRuntime CountedIdentity Increment ListRepeatSlot
  ListExtend ListExtendMethod ListExtendTemporary ListExtendRows ListExtendAccess ListExtendPath
  ListCollectCode ListCollect ListCollectModel ListCollectEmpty ListCollectDrop ListCollectResult.

Local Open Scope Z_scope.

Record collection_path := CollectionPath {
  co_new : loc; co_drop : loc; co_extend : loc; co_null : loc;
  co_method : loc; co_internal : loc; co_path : extension_path;
  co_env : extend_env; co_repeat : repeat_list
}.

Section List.

  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Implicit Types (w : sequence_world Id) (x y : Id) (header : sequence_header Id)
    (xs ys : list Id) (roots : gmultiset Id).

  Variable effects : sequence_effects Id loc.

  Local Notation guard := (extension_guard γ outside resident).
  Local Notation extra := (extension_extra ptr).
  Local Notation cls := (family_class effects ListPayload).
  Local Notation fresh := (fresh_header effects ListPayload).
  Local Notation cleanup := (collect_cleanup token γ η ptr outside resident reserve effects).

  Local Notation result := (collect_result token γ η ptr outside resident reserve effects).

  Definition collection_entries c api none is_list :=
    (fntbl_entry api (impl_PySequence_List (co_new c) (co_drop c) (co_extend c) (co_null c)) ∗
     empty_creator token γ η ptr outside resident reserve effects (co_new c) ∗
     fntbl_entry (co_extend c) (impl__PyList_Extend (co_method c)) ∗
     fntbl_entry (co_method c) (impl_list_extend (ptr none) (co_internal c)) ∗
     extend_entries token reserve effects (co_path c) (co_env c) (co_repeat c)
       (co_internal c) is_list ∗ cleanup (co_drop c))%I.

  Definition collection_layout c :=
    ptr cls = ex_list (co_env c) ∧
      ptr (family_class effects TuplePayload) = ex_tuple (co_env c).

  Theorem wp_PySequence_List_exact c api none is_list w y hy ys :
    collection_layout c -> live (sequence_heap w) none ->
    payloads w !! y = Some (hy, Published (extension_family is_list) ys) ->
    sequence_class hy = family_class effects (extension_family is_list) ->
    (∀ err after, on_build_error effects AllocationFailed w err after -> incomplete_lists after) ->
    (∀ z before, on_item_release effects z before before) ->
    collection_entries c api none is_list -∗ guard y -∗ extra is_list y hy ys -∗
    low_count (ptr none) (max_int u32) -∗ runtime w None -∗
    WP call_ptr api (ptr y) {{ result none is_list w y hy ys }}.
  Proof.
    iIntros ([Hlist Htuple] Hnone Hy Hclass Hclean Hsame)
      "(Hapi & Hnew & Hextend & Hmethod & Hcode & Hcleanup) Hguard Hextra Hnone Hw".
    iAssert (⌜live (sequence_heap w) y⌝)%I as %Hlive.
    { iDestruct "Hw" as (roots pool _) "[Hseq _]".
      iDestruct (sequence_addresses _ _ _ _ _ _ _ Hy with "Hseq") as %[? _]. done. }
    iAssert (loc_in_bounds (ptr y) 0) as "#Hy".
    { iDestruct "Hw" as (roots pool _) "(_ & Hcounts & _)".
      by iDestruct (counted_alive _ _ _ _ _ Hlive with "Hcounts") as "[$ _]". }
    iApply (wp_PySequence_List with "Hapi Hy").
    iPoseProof (wp_empty_public token γ η ptr outside resident reserve effects
      (co_new c) w Hclean with "Hnew Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[[%Hv Herr]|Hlist]".
    - iLeft. iSplit; first done. rewrite /collect_result. iFrame "Hguard Hextra Hnone".
      iDestruct "Herr" as (err after Herr) "Hw".
      iExists (Raised err), after. iSplit; first by iPureIntro; left.
      iSplit; first by iPureIntro; apply val_to_of_loc. done.
    - iDestruct "Hlist" as (x [Hfresh [Hcls ->]]) "(#Hp & Hroot & Hw)".
      iRight. iExists (ptr x). iSplit; first done. iFrame "Hp".
      iApply (wp__PyList_Extend with "Hextend Hmethod").
      have Hne : x ≠ y.
      { intros ->. destruct Hlive as [d Hd]. by rewrite /object_at Hfresh in Hd. }
      set mid := copied effects w ListPayload x [].
      have Hx : payloads mid !! x = Some (fresh, Published ListPayload []).
      { by rewrite /mid /copied /put_payload /= lookup_insert_eq. }
      have Hy' : payloads mid !! y = Some (hy, Published (extension_family is_list) ys).
      { by rewrite /mid /copied /put_payload /= lookup_insert_ne. }
      have Hty : ptr (sequence_class hy) =
          (if is_list then ex_list (co_env c) else ex_tuple (co_env c)).
      { rewrite Hclass. by destruct is_list. }
      iPoseProof (wp_extend_exact_rows token γ η ptr outside resident reserve effects
        (co_path c) (co_env c) (co_repeat c) (co_internal c) is_list mid x y fresh hy [] ys
        Hne Hx Hy' Hlist Hty with "Hcode Hguard Hextra Hw") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (r) "Hout".
      by iApply (collect_extension_status token γ η ptr outside resident reserve effects
        (co_drop c) none is_list w x y hy ys r Hnone ltac:(by split) Hsame
        with "Hcleanup Hnone Hroot Hout").
  Qed.
End List.
