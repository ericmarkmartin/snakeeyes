From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Slices Construction
  SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Indexed Slices.
From SnakeEyes.CPython Require Import ListRuntime ListRuntimeAddresses
  GCTrackFrame NoMemoryGuard ReserveState ReserveHeap ReserveFields ReservePool TupleRows TupleCollectModel TupleCommit
  TupleReadLoans TupleResult TupleArraySupply TupleReserve TupleCacheExact
  TupleAllocatedClients TupleFallback TupleLimit Increment TupleCollectCode TupleArrayFrame
  TupleSliceFrame TupleSliceBounds TupleSliceCopy TupleSliceSegment TupleSliceEntry TupleSliceModel TupleSliceRows TupleSliceClients.
From SnakeEyes.Examples.Sequence Require Import Code.

Local Open Scope Z_scope.

Section Addresses.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable resident : Id -> Prop.

  Lemma reader_readdress w (ptr alt : Id -> loc) p x q h ys flags :
    consistent w -> heap_closed (sequence_heap w) -> addresses_agree w ptr alt ->
    payloads w !! x = Some (h, Published TuplePayload ys) ->
    tuple_reader γ η ptr resident q h ys flags p x ⊣⊢
    tuple_reader γ η alt resident q h ys flags p x.
  Proof.
    intros Hconsistent Hclosed Hagree Hrow.
    destruct (same_sequence_addresses _ _ _ _ _ _ _ Hconsistent Hclosed Hagree Hrow)
      as (Hx & Hcls & Hys).
    by rewrite /tuple_reader /list_handle /tuple_fields Hx Hcls Hys.
  Qed.
End Addresses.

Lemma cut_positive {O} (ys : list O) i j :
  1 ≤ length (segment ys i j) -> cut_in_range (length ys) i.
Proof.
  intros Hpos. have Hlen := cut_length ys i j.
  rewrite /cut_upper in Hlen. rewrite /cut_in_range. lia.
Qed.

Section Cache.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable effects : sequence_effects Id loc.
  Variable env : oom_env.
  Variable track : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation heap := (reserve_heap env track d t interp error_class mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident heap).
  Local Notation reader := (tuple_reader γ η ptr resident).
  Local Notation tpl := (family_class effects TuplePayload).
  Local Notation hit := (cache_hit track d interp ptr outside effects).
  Implicit Types (w : sequence_world Id) (x y : Id) (ys : list Id).

  (* A nonempty cache bucket fixes the memory address of this copy.
     Address selection must preserve both the source's type pointer and
     every occurrence of its inline elements. *)
  Theorem wp_client_tuple_slice_cache cache e c client api p y q h ys flags w iv jv i j x :
    val_to_Z iv ssize_t = Some i -> val_to_Z jv ssize_t = Some j ->
    ptr tpl = cut_class e -> cut_reuse effects h ys i j = false ->
    fntbl_entry client (impl_client_tuple_slice api) -∗ slice_entries e api -∗
    array_entries (sp_alloc c) (sp_array c) (cut_array e) -∗
    hit cache (sp_alloc c) (sp_array c) w (length (segment ys i j)) x -∗
    reader q h ys flags p y -∗ runtime w None -∗
    WP Call (Val client) (Val <$> slice_args p iv jv) {{ v,
      ⌜v = val_of_loc (ptr x) ∧ new_tuple_at effects w x ∧ ¬ resident x⌝ ∗
      reader q h ys flags p y ∗ tuple_row γ η ptr effects x (segment ys i j) ∗ root γ x ∗
      runtime (copied effects w TuplePayload x (segment ys i j)) None }}.
  Proof.
    iIntros (Hi Hj Hclass Hcopy) "Hfn Hapi Harray Hhit Hreader Hw".
    iAssert (⌜live (sequence_heap w) tpl ∧ 1 ≤ length (segment ys i j)⌝)%I as %[Htpl Hpos].
    { iDestruct "Hhit" as (next k helper (_ & [Hn _] & _ & [_ Hcls] & _)) "_".
      iPureIntro. split; last done. exact (live_class _ _ Hcls). }
    have Hrange := cut_positive ys i j Hpos.
    have Hys : segment ys i j ≠ [] by intros Hnil; rewrite Hnil in Hpos; done.
    iDestruct (list_runtime_facts with "Hw") as %[Hconsistent Hclosed].
    iAssert (⌜residents_live resident w ∧ payloads w !! y = Some (h, Published TuplePayload ys)⌝)%I
      as %[Hr Hrow].
    { iDestruct "Hreader" as "(_ & Hpub & _)". iDestruct "Hw" as (roots pool Hr) "[Hseq _]".
      iSplit; first done. by iApply (payload_lookup with "Hseq Hpub"). }
    set alt := cache_addresses ptr w x.
    have Hagree : addresses_agree w ptr alt := cache_existing ptr w x.
    have Hclass' : alt tpl = cut_class e by rewrite -(Hagree tpl Htpl).
    have Hreader := reader_readdress γ η resident _ _ _ p _ q _ _ flags
      Hconsistent Hclosed Hagree Hrow.
    iEval (rewrite Hreader) in "Hreader".
    iPoseProof (list_runtime_readdress _ _ _ _ _ _ _ _ _ _ Hagree with "Hw") as "Hw".
    iPoseProof (cache_context with "Hhit") as "Hhit".
    iAssert (slice_copy alt outside heap (cached_effects effects) x e c w (segment ys i j))
      with "[Harray Hhit]" as "Hservices".
    { iApply (array_sources _ _ _ _ _ _ _ _ _ _ _ Hys with "Harray").
      by iApply (tuple_cache_reserved with "Hhit"). }
    iPoseProof (wp_client_tuple_copy token γ η alt outside resident heap (cached_effects effects) x
      e c client api p y q h ys flags w iv jv i j Hi Hj Hclass' Htpl Hcopy Hrange
      with "Hfn Hapi Hservices Hreader Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Hreader Hout]".
    iEval (rewrite /tuple_result decide_False //) in "Hout".
    iDestruct (cache_published token γ η ptr outside resident effects env track d t interp
      error_class mt w x (segment ys i j) v Hr with "Hout") as "[$ Hout]".
    rewrite Hreader. by iFrame.
  Qed.

  Variable collecting word : Z -> iProp Σ.
  Local Notation miss := (tuple_cache_miss track interp).
  Local Notation request :=
    (tuple_storage_request env track d t interp token collecting word ptr outside effects).

  Theorem wp_client_tuple_slice_allocated cache e c client api p y q h ys flags w iv jv i j :
    val_to_Z iv ssize_t = Some i -> val_to_Z jv ssize_t = Some j ->
    ptr tpl = cut_class e -> live (sequence_heap w) tpl ->
    cut_reuse effects h ys i j = false ->
    0 < length (segment ys i j) ≤ tuple_limit -> allocation_errors interp effects w ->
    fntbl_entry client (impl_client_tuple_slice api) -∗ slice_entries e api -∗
    array_entries (sp_alloc c) (sp_array c) (cut_array e) -∗
    miss cache (sp_alloc c) (length (segment ys i j)) -∗
    request (sp_alloc c) (sp_array c) w (length (segment ys i j)) -∗
    reader q h ys flags p y -∗ runtime w None -∗
    WP Call (Val client) (Val <$> slice_args p iv jv) {{ v, reader q h ys flags p y ∗
      tuple_copied token γ η ptr outside resident heap effects w (segment ys i j) v }}.
  Proof.
    iIntros (Hi Hj Hclass Htpl Hcopy Hn Herr) "Hfn Hapi Harray Hmiss Hrequest Hreader Hw".
    have Hys : segment ys i j ≠ [] by intros Hnil; rewrite Hnil in Hn; simpl in Hn; lia.
    have Hrange := cut_positive ys i j ltac:(lia).
    iPoseProof (wp_client_tuple_copy token γ η ptr outside resident heap effects y
      e c client api p y q h ys flags w iv jv i j Hi Hj Hclass Htpl Hcopy Hrange
      with "Hfn Hapi [Harray Hmiss Hrequest] Hreader Hw") as "Hrun".
    { iApply (array_sources _ _ _ _ _ _ _ _ _ _ _ Hys with "Harray").
      by iApply (tuple_miss_reserved env track d t interp error_class mt token collecting word
        ptr outside effects _ _ _ _ _ Hn Herr with "Hmiss Hrequest"). }
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ Hresult]".
    by iEval (rewrite /tuple_result decide_False //) in "Hresult".
  Qed.
End Cache.

Section Empty.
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
  Local Notation tpl := (family_class effects TuplePayload).

  (* Starts at the logical end use a one-past address. No element read,
     allocator call or free-list access occurs for this copy. *)
  Theorem wp_client_tuple_slice_empty e c client api p y q h ys flags w iv jv i j :
    val_to_Z iv ssize_t = Some i -> val_to_Z jv ssize_t = Some j ->
    ptr tpl = cut_class e -> live (sequence_heap w) tpl ->
    cut_reuse effects h ys i j = false -> cut_in_range (length ys) i ->
    segment ys i j = [] -> exact_empty effects empty w -> ptr empty = empty_tuple (sp_runtime c) ->
    fntbl_entry client (impl_client_tuple_slice api) -∗ slice_entries e api -∗
    fntbl_entry (cut_array e) (array_body (sp_array c)) -∗
    fntbl_entry (ta_empty (sp_array c)) (impl_tuple_get_empty (sp_runtime c)) -∗
    loc_in_bounds (sp_runtime c) (ly_size struct_runtime) -∗
    low_count (ptr empty) (max_int u32) -∗ reader q h ys flags p y -∗ runtime w None -∗
    WP Call (Val client) (Val <$> slice_args p iv jv) {{ v,
      ⌜v = val_of_loc (ptr empty)⌝ ∗ reader q h ys flags p y ∗
      low_count (ptr empty) (max_int u32) ∗ root γ empty ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hj Hclass Htpl Hcopy Hrange Hnil Hempty Heq)
      "Hfn Hapi Harray Hget Hrt Hsat Hreader Hw".
    iPoseProof (wp_client_tuple_copy token γ η ptr outside resident reserve effects empty
      e c client api p y q h ys flags w iv jv i j Hi Hj Hclass Htpl Hcopy Hrange
      with "Hfn Hapi [Harray Hget Hrt Hsat] Hreader Hw") as "Hrun".
    { rewrite /slice_copy /tuple_path Hnil. by iFrame. }
    iApply (wp_wand with "Hrun"). iIntros (v) "[Hreader Hresult]".
    iEval (rewrite /tuple_result Hnil) in "Hresult".
    iDestruct "Hresult" as "([-> _] & Hsat & Hroot & Hw)". by iFrame.
  Qed.
End Empty.
