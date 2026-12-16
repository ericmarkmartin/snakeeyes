From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction
  SequenceStorage SequenceProducts SequenceDispatch Collections.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import Unary Indexed PointerArray Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool ListRuntime SizeDispatch
  ArrayCopyCounts TupleCollectModel TupleResult TupleListApi SequenceTuple TupleDispatchApi
  GCTrackFrame NoMemoryGuard ReserveState ReserveHeap ListAsTuple TupleArrayFrame TupleAlloc
  TupleRows TupleRecycle TupleReserve TupleClients.
From SnakeEyes.Examples.Collections Require Import Code.

Local Open Scope Z_scope.

Section Source.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable effects : sequence_effects Id loc.
  Variable empty : Id.

  Definition copy_entries c api :=
    (as_tuple_entries (cp_source c) api ∗
     fntbl_entry (ts_array (cp_source c)) (array_body (cp_array c)) ∗
     fntbl_entry (ta_alloc (cp_array c)) (tuple_alloc_body (cp_alloc c)) ∗
     copy_retain (ta_newref (cp_array c)))%I.

  Lemma tuple_sources_conversion reserve c api w ys :
    ys ≠ [] ->
    copy_entries c api -∗
    tuple_sources ptr outside reserve effects (cp_alloc c) (cp_array c) w (length ys) -∗
    conversion_entries ptr outside reserve effects empty c api w ys.
  Proof.
    iIntros (Hys) "(Hapi & Harray & Halloc & Hretain) Hsources".
    rewrite /conversion_entries /tuple_path decide_False; last done.
    iFrame "Hapi Harray Halloc Hretain".
    iApply (tuple_supply_from_cache with "Hsources"). destruct ys; [done|simpl; lia].
  Qed.

  Variable env : oom_env.
  Variable track : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation heap := (reserve_heap env track d t interp error_class mt).
  Local Notation hit := (cache_hit track d interp ptr outside effects).

  Lemma cached_conversion cache c api w ys x :
    ys ≠ [] -> copy_entries c api -∗
    hit cache (cp_alloc c) (cp_array c) w (length ys) x -∗
    conversion_entries ptr outside heap effects empty c api w ys.
  Proof.
    iIntros (Hys) "Hcode Hhit". iApply (tuple_sources_conversion _ _ _ _ _ Hys with "Hcode").
    by iApply (tuple_cache_reserved with "Hhit").
  Qed.

  Context `{!objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable resident : Id -> Prop.
  Variable base : collection_model (sequence_world Id) Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident heap).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation model := (tuple_collection effects empty base).

  (* These are the same ordinary collection postconditions as the abstract
     wrappers. The premises here consist of code pointers and heap cells. *)
  Theorem wp_client_list_tuple_cached cache c client api p w y ys x :
    storage_contents ListPayload w y = Some ys -> ys ≠ [] ->
    fntbl_entry client (impl_client_list_tuple api) -∗ copy_entries c api -∗
    hit cache (cp_alloc c) (cp_array c) w (length ys) x -∗
    receiver p y -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p y ∗
      object_post runtime owned (collect_call model ListTuple y w) v }}.
  Proof.
    iIntros (Hy Hys) "Hclient Hcode Hhit Hp Hw".
    iPoseProof (cached_conversion _ _ _ _ _ _ Hys with "Hcode Hhit") as "Hentries".
    by iApply (wp_client_list_tuple token γ η ptr outside resident heap effects empty base
      c client api p w y ys Hy with "Hclient Hentries Hp Hw").
  Qed.

  Theorem wp_client_sequence_tuple_cached cache path c client api p w y h ys x :
    tuple_types ptr effects path -> live (sequence_heap w) (family_class effects TuplePayload) ->
    payloads w !! y = Some (h, Published ListPayload ys) ->
    sequence_class h = family_class effects ListPayload -> ys ≠ [] ->
    fntbl_entry client (impl_client_sequence_tuple api) -∗ tuple_entries path api -∗
    copy_entries c (td_as_tuple path) -∗
    hit cache (cp_alloc c) (cp_array c) w (length ys) x -∗
    receiver p y -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p y ∗
      object_post runtime owned (collect_call model SequenceTuple y w) v }}.
  Proof.
    iIntros (Htypes Htpl Hy Hclass Hys) "Hclient Hdispatch Hcode Hhit Hp Hw".
    iPoseProof (cached_conversion _ _ _ _ _ _ Hys with "Hcode Hhit") as "Hentries".
    by iApply (wp_client_sequence_tuple_list token γ η ptr outside resident heap effects empty base
      path c client api p w y h ys Htypes Htpl Hy Hclass with "Hclient Hdispatch Hentries Hp Hw").
  Qed.
End Source.
