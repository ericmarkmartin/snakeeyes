From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction
  SequenceStorage SequenceProducts SequenceDispatch Collections.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import Unary Indexed PointerArray Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRows ListRuntime
  SizeDispatch TupleCollectModel ArrayCopyCounts ListRetain ListSetRelease TupleResult
  TupleListApi SequenceTuple TypeChecks CountedIdentity ListExtendAccess ReferenceWrappers Retain.

Local Open Scope Z_scope.

Section Conversion.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Implicit Types (w : sequence_world Id) (x y : Id) (xs ys : list Id) (roots : gmultiset Id).

  Variable empty : Id.
  Local Notation owned := (counted_owned γ ptr).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Local Notation entries := (conversion_entries ptr outside reserve effects empty).
  Local Notation lst := (family_class effects ListPayload).
  Local Notation tpl := (family_class effects TuplePayload).
  Local Notation result := (tuple_result token γ η ptr outside resident reserve effects empty).

  Definition tuple_types d :=
    ptr lst = td_list d ∧ ptr tpl = td_tuple d ∧ lst ≠ tpl.

  (* Distinct logical classes have distinct machine addresses because
     both live headers have disjoint upper count words. *)
  Theorem wp_sequence_list_to_tuple d c api w y h ys :
    tuple_types d -> live (sequence_heap w) tpl ->
    payloads w !! y = Some (h, Published ListPayload ys) -> sequence_class h = lst ->
    tuple_entries d api -∗ entries c (td_as_tuple d) w ys -∗ runtime w None -∗
    WP call_ptr api (ptr y) {{ result w ys }}.
  Proof.
    iIntros ([Hlist [Htuple Hne]] Htpl Hy Hclass) "Hdispatch Hcode Hw".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (sequence_addresses _ _ _ _ _ _ _ Hy with "Hseq") as %[_ Hlst].
    rewrite Hclass in Hlst.
    iDestruct (separate_headers ptr _ _ _ Hlst Htpl with "Hupper") as %Hseparate.
    iEval (rewrite /list_rows (big_sepM_delete _ _ _ _ Hy)) in "Hrows".
    iDestruct "Hrows" as "[[Hpub Hentry] Hrest]".
    iDestruct "Hentry" as (src cap flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    iEval (rewrite Hclass) in "Htype".
    iApply (wp_PySequence_Tuple_exact d api (ptr y) (ptr lst) (counts (sequence_heap w) roots)
      _ ltac:(by right) with "Hdispatch [] [] Htype Hcounts").
    - by iIntros "!>"; iApply counted_alive.
    - rewrite -Htuple. by iIntros "!>"; iApply counted_alive.
    - iIntros "Htype Hcounts". rewrite /dispatch_target /same_type -Htuple bool_decide_false;
        last by intros Heq; apply Hne, Hseparate.
      have Hcontents : storage_contents ListPayload w y = Some ys
        by rewrite /storage_contents Hy /= initialized_full.
      iApply (wp_list_to_tuple_rows token γ η ptr outside resident reserve effects empty
        c (td_as_tuple d) w y ys Hcontents with "Hcode").
      iExists roots, pool. iFrame. iSplit; first done.
      iApply (close_list_row _ _ _ _ _ _ _ _ Hy with
        "Hpub [Htype Hflags Hheader Hslots] Hrest").
      iExists src, cap, flags. rewrite Hclass. by iFrame.
  Qed.

  (* Checking the tuple class first avoids any need for a list-class
     witness, allocator, or element storage in the reuse case. *)
  Theorem wp_sequence_reuse_tuple d api w y h ys :
    ptr tpl = td_tuple d ->
    payloads w !! y = Some (h, Published TuplePayload ys) -> sequence_class h = tpl ->
    tuple_entries d api -∗ copy_retain (td_newref d) -∗
    object_type (ptr y) (ptr tpl) -∗ runtime w None -∗
    WP call_ptr api (ptr y) {{ v, ⌜v = val_of_loc (ptr y)⌝ ∗
      object_type (ptr y) (ptr tpl) ∗ root γ y ∗ runtime w None }}.
  Proof.
    iIntros (Htuple Hy Hclass) "Hdispatch Hretain Htype Hw".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (sequence_addresses _ _ _ _ _ _ _ Hy with "Hseq") as %[Hlive Htpl].
    rewrite Hclass in Htpl.
    iApply (wp_PySequence_Tuple_exact d api (ptr y) (ptr tpl) (counts (sequence_heap w) roots)
      _ ltac:(by left) with "Hdispatch [] [] Htype Hcounts").
    - by iIntros "!>"; iApply counted_alive.
    - rewrite -Htuple. by iIntros "!>"; iApply counted_alive.
    - iIntros "Htype Hcounts".
      rewrite /dispatch_target /same_type -Htuple bool_decide_true; last done.
      iPoseProof (list_retain_live token γ η ptr outside resident reserve y w None Hlive
        with "[Hseq Hcounts Hupper Hrows Hreserve]") as "Hcount".
      { iExists roots, pool. by iFrame. }
      iDestruct "Hretain" as (inc) "[Hnew Hinc]".
      iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc (ptr y)) with "Hnew").
      iApply (wp_retain with "Hinc"). iApply (can_retain_mono with "Hcount").
      iIntros "[[_ Hroot] Hw]". by iFrame.
  Qed.

  Variable base : collection_model (sequence_world Id) Id loc.
  Local Notation model := (tuple_collection effects empty base).

  Theorem wp_PySequence_Tuple_list d c api p w y h ys :
    tuple_types d -> live (sequence_heap w) tpl ->
    payloads w !! y = Some (h, Published ListPayload ys) -> sequence_class h = lst ->
    tuple_entries d api -∗ entries c (td_as_tuple d) w ys -∗ receiver p y -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p y ∗
      object_post runtime owned (collect_call model SequenceTuple y w) v }}.
  Proof.
    iIntros (Htypes Htpl Hy Hclass) "Hdispatch Hcode [-> Hy] Hw".
    iPoseProof (wp_sequence_list_to_tuple d c api w y h ys Htypes Htpl Hy Hclass
      with "Hdispatch Hcode Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hv". iSplitL "Hy"; first by iFrame.
    iDestruct (tuple_result_contract with "Hv") as (out after Hstep) "Hresult".
    iExists out, after. iFrame. iPureIntro.
    by apply (proj2 (exact_list_to_tuple_call effects empty base _ _ _ _ _ _ Hy Hclass)).
  Qed.

  Theorem wp_PySequence_Tuple_reuse d api p w y h ys :
    ptr tpl = td_tuple d ->
    payloads w !! y = Some (h, Published TuplePayload ys) -> sequence_class h = tpl ->
    tuple_entries d api -∗ copy_retain (td_newref d) -∗
    object_type (ptr y) (ptr tpl) -∗ receiver p y -∗ runtime w None -∗
    WP call_ptr api p {{ v, object_type (ptr y) (ptr tpl) ∗ receiver p y ∗
      object_post runtime owned (collect_call model SequenceTuple y w) v }}.
  Proof.
    iIntros (Htuple Hy Hclass) "Hdispatch Hretain Htype [-> Hy] Hw".
    iPoseProof (wp_sequence_reuse_tuple d api w y h ys Htuple Hy Hclass
      with "Hdispatch Hretain Htype Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(-> & $ & Hroot & Hw)".
    iSplitL "Hy"; first by iFrame. iExists (Returned y), w. iSplit.
    - iPureIntro. by apply (proj2 (exact_tuple_call effects empty base _ _ _ _ _ _ Hy Hclass)).
    - by iApply (list_root_optional with "Hroot Hw").
  Qed.
End Conversion.
