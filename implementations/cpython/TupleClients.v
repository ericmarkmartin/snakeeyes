From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction
  SequenceStorage SequenceProducts SequenceDispatch Collections.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import Unary Indexed PointerArray Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool ListRuntime SizeDispatch
  ArrayCopyCounts TupleCollectModel TupleResult TupleListApi SequenceTuple TupleDispatchApi.
From SnakeEyes.Examples.Collections Require Import Code.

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
  Local Notation entries := (conversion_entries ptr outside reserve effects empty).
  Local Notation lst := (family_class effects ListPayload).
  Local Notation tpl := (family_class effects TuplePayload).
  Local Notation result := (tuple_result token γ η ptr outside resident reserve effects empty).

  Variable base : collection_model (sequence_world Id) Id loc.
  Local Notation model := (tuple_collection effects empty base).

  (* Retain the stronger physical result for clients which will inspect
     the copied tuple's fields or read one of its inline elements. *)
  Theorem wp_client_list_tuple_rows c client api p w y ys :
    storage_contents ListPayload w y = Some ys ->
    fntbl_entry client (impl_client_list_tuple api) -∗ entries c api w ys -∗
    receiver p y -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p y ∗ result w ys v }}.
  Proof.
    iIntros (Hy) "Hclient Hcode [-> Hy] Hw".
    iApply (wp_forward_ptr with "Hclient").
    iPoseProof (wp_list_to_tuple_rows token γ η ptr outside resident reserve effects empty
      c api w y ys Hy with "Hcode Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "$". by iFrame.
  Qed.

  Theorem wp_client_list_tuple c client api p w y ys :
    storage_contents ListPayload w y = Some ys ->
    fntbl_entry client (impl_client_list_tuple api) -∗ entries c api w ys -∗
    receiver p y -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p y ∗
      object_post runtime owned (collect_call model ListTuple y w) v }}.
  Proof.
    iIntros (Hy) "Hclient Hcode Hp Hw". iApply (wp_forward_ptr with "Hclient").
    by iApply (wp_PyList_AsTuple_storage token γ η ptr outside resident reserve effects empty base
      c api p w y ys Hy with "Hcode Hp Hw").
  Qed.

  Theorem wp_client_sequence_tuple_list d c client api p w y h ys :
    tuple_types ptr effects d -> live (sequence_heap w) tpl ->
    payloads w !! y = Some (h, Published ListPayload ys) -> sequence_class h = lst ->
    fntbl_entry client (impl_client_sequence_tuple api) -∗ tuple_entries d api -∗
    entries c (td_as_tuple d) w ys -∗ receiver p y -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p y ∗
      object_post runtime owned (collect_call model SequenceTuple y w) v }}.
  Proof.
    iIntros (Htypes Htpl Hy Hclass) "Hclient Hdispatch Hcode Hp Hw".
    iApply (wp_forward_ptr with "Hclient").
    by iApply (wp_PySequence_Tuple_list token γ η ptr outside resident reserve effects empty base
      d c api p w y h ys Htypes Htpl Hy Hclass with "Hdispatch Hcode Hp Hw").
  Qed.

  Theorem wp_client_sequence_tuple_reuse d client api p w y h ys :
    ptr tpl = td_tuple d ->
    payloads w !! y = Some (h, Published TuplePayload ys) -> sequence_class h = tpl ->
    fntbl_entry client (impl_client_sequence_tuple api) -∗ tuple_entries d api -∗
    copy_retain (td_newref d) -∗ object_type (ptr y) (ptr tpl) -∗ receiver p y -∗ runtime w None -∗
    WP call_ptr client p {{ v, object_type (ptr y) (ptr tpl) ∗ receiver p y ∗
      object_post runtime owned (collect_call model SequenceTuple y w) v }}.
  Proof.
    iIntros (Htuple Hy Hclass) "Hclient Hdispatch Hretain Htype Hp Hw".
    iApply (wp_forward_ptr with "Hclient").
    by iApply (wp_PySequence_Tuple_reuse token γ η ptr outside resident reserve effects empty base
      d api p w y h ys Htuple Hy Hclass with "Hdispatch Hretain Htype Hp Hw").
  Qed.
End Conversion.
