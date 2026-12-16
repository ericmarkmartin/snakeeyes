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
  TupleRows TupleRecycle TupleReserve TupleClients TupleLimit TupleCachedClients TupleFallback.
From SnakeEyes.Examples.Collections Require Import Code.

Local Open Scope Z_scope.

Section Allocation.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable env : oom_env.
  Variable track : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable collecting word : Z -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable effects : sequence_effects Id loc.
  Variable empty : Id.
  Variable base : collection_model (sequence_world Id) Id loc.
  Local Notation heap := (reserve_heap env track d t interp error_class mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident heap).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation model := (tuple_collection effects empty base).
  Local Notation miss := (tuple_cache_miss track interp).
  Local Notation request :=
    (tuple_storage_request env track d t interp token collecting word ptr outside effects).
  Local Notation entries := (conversion_entries ptr outside heap effects empty).
  Local Notation result := (tuple_result token γ η ptr outside resident heap effects empty).
  Implicit Types (w : sequence_world Id) (ys : list Id).

  Definition allocation_errors w :=
    ∀ pool, on_build_error effects AllocationFailed w (selected_error interp pool) w.

  Lemma allocated_conversion cache c api w ys :
    0 < Z.of_nat (length ys) ≤ tuple_limit -> allocation_errors w ->
    copy_entries c api -∗ miss cache (cp_alloc c) (length ys) -∗
    request (cp_alloc c) (cp_array c) w (length ys) -∗ entries c api w ys.
  Proof.
    iIntros (Hn Herr) "Hcopy Hmiss Hrequest".
    have Hys : ys ≠ [] by intros ->; simpl in Hn; lia.
    iApply (tuple_sources_conversion _ _ _ _ _ _ _ _ _ Hys with "Hcopy").
    by iApply (tuple_miss_reserved env track d t interp error_class mt token collecting word
      ptr outside effects _ _ _ _ _ Hn Herr with "Hmiss Hrequest").
  Qed.

  (* The ordinary malloc callback can return NULL. The same proof then
     follows the emergency exception path and restores the source row. *)
  Theorem wp_client_list_tuple_rows_allocated cache c client api p w y ys :
    storage_contents ListPayload w y = Some ys ->
    0 < Z.of_nat (length ys) ≤ tuple_limit -> allocation_errors w ->
    fntbl_entry client (impl_client_list_tuple api) -∗ copy_entries c api -∗
    miss cache (cp_alloc c) (length ys) -∗ request (cp_alloc c) (cp_array c) w (length ys) -∗
    receiver p y -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p y ∗ result w ys v }}.
  Proof.
    iIntros (Hy Hn Herr) "Hclient Hcopy Hmiss Hrequest Hp Hw".
    iPoseProof (allocated_conversion _ _ _ _ _ Hn Herr
      with "Hcopy Hmiss Hrequest") as "Hentries".
    by iApply (wp_client_list_tuple_rows token γ η ptr outside resident heap effects empty
      c client api p w y ys Hy with "Hclient Hentries Hp Hw").
  Qed.

  Theorem wp_client_sequence_tuple_allocated cache path c client api p w y h ys :
    tuple_types ptr effects path -> live (sequence_heap w) (family_class effects TuplePayload) ->
    payloads w !! y = Some (h, Published ListPayload ys) ->
    sequence_class h = family_class effects ListPayload ->
    0 < Z.of_nat (length ys) ≤ tuple_limit -> allocation_errors w ->
    fntbl_entry client (impl_client_sequence_tuple api) -∗ tuple_entries path api -∗
    copy_entries c (td_as_tuple path) -∗ miss cache (cp_alloc c) (length ys) -∗
    request (cp_alloc c) (cp_array c) w (length ys) -∗ receiver p y -∗ runtime w None -∗
    WP call_ptr client p {{ v, receiver p y ∗
      object_post runtime owned (collect_call model SequenceTuple y w) v }}.
  Proof.
    iIntros (Htypes Htpl Hy Hclass Hn Herr) "Hclient Hdispatch Hcopy Hmiss Hrequest Hp Hw".
    iPoseProof (allocated_conversion _ _ _ _ _ Hn Herr
      with "Hcopy Hmiss Hrequest") as "Hentries".
    by iApply (wp_client_sequence_tuple_list token γ η ptr outside resident heap effects empty base
      path c client api p w y h ys Htypes Htpl Hy Hclass with "Hclient Hdispatch Hentries Hp Hw").
  Qed.
End Allocation.
