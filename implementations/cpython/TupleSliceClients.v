From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Slices Construction
  SequenceStorage SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import Indexed Sequence Slices Reference Forward.
From SnakeEyes.Examples.Sequence Require Import Code Proof.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime ListSetRelease
  ArrayCopyCounts ListExtendAccess TupleReadLoans TupleResult TupleCollectModel TupleSliceFrame
  TupleSliceBounds TupleSliceCopy TupleSliceEntry TupleSliceModel TupleSliceRows TupleSliceApi.

Local Open Scope string_scope.

Local Open Scope Z_scope.

Section Clients.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Variable empty : Id.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation reader := (tuple_reader γ η ptr resident).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation tpl := (family_class effects TuplePayload).
  Local Notation services := (slice_services ptr outside reserve effects empty).
  Implicit Types (w : sequence_world Id) (x : Id) (ys : list Id)
    (h : sequence_header Id) (i j : Z).

  Variable base : slice_model (sequence_world Id) Id loc.
  Local Notation model := (tuple_slice_model effects empty base).

  (* The generated Stable ABI client takes signed arguments unchanged.
     The physical precondition is specific to this start and this row. *)
  Theorem wp_client_tuple_slice e client api p x q h ys flags w iv jv i j :
    val_to_Z iv ssize_t = Some i -> val_to_Z jv ssize_t = Some j ->
    ptr tpl = cut_class e -> live (sequence_heap w) tpl ->
    (exact_empty effects x w -> x = empty) -> cut_in_range (length ys) i ->
    fntbl_entry client (impl_client_tuple_slice api) -∗
    slice_entries e api -∗ services e w h ys i j -∗
    reader q h ys flags p x -∗ runtime w None -∗
    WP Call (Val client) (Val <$> slice_args p iv jv)
      {{ sequence_result runtime (reader q h ys flags) owned p x
        (slice_get model (PayloadSlice TuplePayload) x i j w) }}.
  Proof.
    iIntros (Hi Hj Hclass Htpl Hcanonical Hrange) "Hfn Hapi Hservices Hreader Hw".
    iApply (wp_forward bounds_args client api (slice_args p iv jv) with "Hfn");
      [check_forwarder|check_arguments|].
    by iApply (wp_PyTuple_GetSlice_storage token γ η ptr outside resident reserve effects empty
      base e api p x q h ys flags w iv jv i j Hi Hj Hclass Htpl Hcanonical Hrange
      with "Hapi Hservices Hreader Hw").
  Qed.

  Theorem wp_client_tuple_whole e client api p x q h ys flags w iv jv i j :
    val_to_Z iv ssize_t = Some i -> val_to_Z jv ssize_t = Some j ->
    ptr tpl = cut_class e -> sequence_class h = tpl -> i ≤ 0 -> (length ys ≤ j ∨ ys = []) ->
    fntbl_entry client (impl_client_tuple_slice api) -∗
    slice_entries e api -∗ copy_retain (cut_retain e) -∗
    reader q h ys flags p x -∗ runtime w None -∗
    WP Call (Val client) (Val <$> slice_args p iv jv) {{ v, reader q h ys flags p x ∗
      ⌜v = val_of_loc (ptr x)⌝ ∗ root γ x ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hj Hclass Htype Hlo Hspan) "Hfn Hapi Hretain Hreader Hw".
    iApply (wp_forward bounds_args client api (slice_args p iv jv) with "Hfn");
      [check_forwarder|check_arguments|].
    by iApply (wp_tuple_slice_reuse token γ η ptr outside resident reserve effects
      e api p x q h ys flags w iv jv i j Hi Hj Hclass Htype Hlo Hspan
      with "Hapi Hretain Hreader Hw").
  Qed.

  (* Keep the allocator's full physical output. For a nonempty copy
     this exposes the new row or the allocation failure with the source
     restored. Empty copies expose the saturated singleton. *)
  Theorem wp_client_tuple_copy e c client api p x q h ys flags w iv jv i j :
    val_to_Z iv ssize_t = Some i -> val_to_Z jv ssize_t = Some j ->
    ptr tpl = cut_class e -> live (sequence_heap w) tpl ->
    cut_reuse effects h ys i j = false -> cut_in_range (length ys) i ->
    fntbl_entry client (impl_client_tuple_slice api) -∗ slice_entries e api -∗
    slice_copy ptr outside reserve effects empty e c w (segment ys i j) -∗
    reader q h ys flags p x -∗ runtime w None -∗
    WP Call (Val client) (Val <$> slice_args p iv jv) {{ v, reader q h ys flags p x ∗
      tuple_result token γ η ptr outside resident reserve effects empty w (segment ys i j) v }}.
  Proof.
    iIntros (Hi Hj Hclass Htpl Hcopy Hrange) "Hfn Hapi Hcopy Hreader Hw".
    iApply (wp_forward bounds_args client api (slice_args p iv jv) with "Hfn");
      [check_forwarder|check_arguments|].
    iPoseProof (wp_tuple_slice_rows token γ η ptr outside resident reserve effects empty
      e api p x q h ys flags w iv jv i j Hi Hj Hclass Htpl
      with "Hapi [Hcopy] [] Hreader Hw") as "Hrun".
    { rewrite /slice_services Hcopy. by iExists c. }
    { by iLeft. }
    by iEval (rewrite /slice_output Hcopy) in "Hrun".
  Qed.
End Clients.
