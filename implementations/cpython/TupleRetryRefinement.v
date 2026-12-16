From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GC Memory Indexed Construction SequenceStorage SequenceProducts
  Result OccupiedTuple TupleObservation TupleWitness.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import OutputBytes Unary Binary Ternary Memory Binding SavedRetry.
From SnakeEyes.CPython Require Import Increment SequenceCheck ListRuntime
  TupleCollectModel TupleCommit TuplePrivate TupleObserver GCTrackFrame
  CapsuleCheck CapsuleDrop CapsuleTuple CapsuleSetup LeafRegistration LeafRetirement
  LeafAddress CapsuleRegister GCControlState GCType GCHeader GCNewFrame ObjectDropType
  NoMemoryGuard ReserveState ReservePool ReserveHeap ReserveLink TransientGC
  CapsuleBuild CapsuleLinked MemoryTable MemoryApi MemoryGC ReserveRollback
  TuplePoolFrame TuplePushFrame TupleFreeFrame TupleVacantDrop TupleReturnCache
  TupleRollback TupleObtain TuplePending TupleWitness ReserveTake ReserveRetryView ReferenceCounts TupleWitnessRefinement
  TupleWitnessCold TupleColdRefinement TupleRetry TupleRetryCold TupleMiss.
From SnakeEyes.Examples.Construction Require Import Code Proof Retry.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Projection.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident (λ _ _, emp%I)).
  Implicit Types (w : sequence_world Id) (x y k : Id) (flags : Z).
  Variable o : tuple_observer.
  Local Notation cls := (family_class effects TuplePayload).

  Local Notation d := (obs_drop o).
  Local Notation service := (cap_service d).
  Local Notation ty := (cap_base service).
  Variable s : observer_setup.
  Variable g : gc_new_env.
  Variable collecting word : Z -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable r : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation heap := (reserve_heap env c r t interp error_class mt).
  Local Notation controls := (allocation_controls interp collecting word).
  Local Notation rt := (reserve_runtime r).
  Local Notation recovery := (recovered env c r t interp error_class mt).

  Variable e : tuple_drop.
  Variable push : tuple_push.

  Local Notation combined := (list_runtime token γ η ptr outside resident heap).
  Local Notation attempt k y := (λ start, tuple_witness effects start k y).
  Definition retry_result_at original cell y k w dst :=
    (saved_output combined (counted_owned γ ptr) (error_owner r interp error_class)
      (output_bytes void* original cell) (λ x, observed ptr cell y ∗ tuple_row γ η ptr effects x [y])%I
      (attempt k y) w dst).
  Local Notation warm := (witness_entries o s g collecting word env c r t interp e push).
  Local Notation cold := (cold_witness_entries ptr effects o s g collecting word env c r
    t interp e push).
  Local Notation selected := (selected_error interp).

  Definition cached_errors w x pool :=
    let mid := one_hole effects w x in
    on_build_error effects AllocationFailed mid (selected pool) mid.

  Theorem wp_client_tuple_retry_cached_api_at original client make get a N table w x y flags k cell gcflags pool z b count next dst :
    address_supply ptr outside w -> ty = ptr k ->
    is_class (sequence_heap w) k -> new_tuple_at effects w x -> outside x = 0%nat ->
    live (sequence_heap w) y -> feature flags (1 ≪ 26) = true -> plain_gc_flags gcflags ->
    permits_retirement outside effects w x y k ->
    cap_runtime d = rt -> rt = runtime_global (initialize_env g) ->
    gc_tls (cap_control d) = thread_tls c ->
    push_tls push = thread_tls c -> td_runtime e = rt -> push_base push = ptr cls ->
    0 ≤ allocations_count z -> (allocations_count z + 1) ∈ i32 ->
    1 ≤ count ≤ 2000 -> 50 < b ->
    cached_errors w x pool -> cached_errors w x (consume_reserve pool) ->
    fntbl_entry client (impl_client_tuple_retry get make) -∗ saved_cell dst None -∗
    warm make a -∗ take_entries c get -∗ fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    observer_header o g gcflags -∗ type_flags (ptr cls) flags -∗
    drop_budget t b -∗ destructor_slot (ptr cls) (td_self e) -∗
    witness_cache ptr effects interp x count next -∗ runtime w None -∗ heap pool None -∗
    controls z -∗ output_bytes void* original cell -∗
    WP call_three client (ptr y) (val_of_loc cell) dst {{ retry_result_at original cell y k w dst }}.
  Proof.
    iIntros (Haddr Hk Hclass Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hcount Hb Hfirst Hretry)
      "Hclient Hdst Hentries Hget Htable Hmalloc Hfree Hheader Hflags Hbudget Hslot Hcache
       Hw Hpool Hctrl Hcell".
    iPoseProof (wp_client_tuple_retry_cached_at token γ η ptr outside resident effects o s g
      collecting word env c r t interp error_class mt e push original client make get a N table
      w x y flags k cell gcflags pool z b count next dst
      Haddr Hk Hclass Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hcount Hb with
      "Hclient Hdst Hentries Hget Htable Hmalloc Hfree Hheader Hflags Hbudget Hslot Hcache
       Hw Hpool Hctrl Hcell") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "H". iDestruct "H" as (written) "[Hdst H]".
    iExists written. iFrame "Hdst".
    iApply (retry_view r interp error_class combined (counted_owned γ ptr) _ _
      (attempt k y) _ pool w written v with "H").
    { apply witness_raised. right. exists x. destruct Hnew. by repeat split. }
    iIntros (state Hstate) "Hresult".
    have Herr : cached_errors w x state by destruct Hstate as [-> | ->].
    by iApply (witness_refines_at token γ η ptr outside resident effects o g collecting word
      env c r t interp error_class mt e original w x y flags k cell gcflags state z b count next v
      Hclass Hnew Herr with "Hresult").
  Qed.

  Theorem wp_client_tuple_retry_cold_api_at original client make get a N table w y flags k cell gcflags pool z b dst :
    address_supply ptr outside w -> ty = ptr k ->
    is_class (sequence_heap w) k -> is_class (sequence_heap w) cls ->
    live (sequence_heap w) y -> feature flags (1 ≪ 26) = true ->
    plain_gc_flags flags -> plain_gc_flags gcflags ->
    (∀ x, new_tuple_at effects w x -> outside x = 0%nat ->
      permits_retirement outside effects w x y k) ->
    cap_runtime d = rt -> rt = runtime_global (initialize_env g) ->
    gc_tls (cap_control d) = thread_tls c ->
    push_tls push = thread_tls c -> td_runtime e = rt -> push_base push = ptr cls ->
    0 ≤ allocations_count z -> (allocations_count z + 2) ∈ i32 -> 50 < b ->
    witness_errors outside effects interp w pool ->
    witness_errors outside effects interp w (consume_reserve pool) ->
    fntbl_entry client (impl_client_tuple_retry get make) -∗ saved_cell dst None -∗
    cold make a -∗ warm make a -∗ take_entries c get -∗
    fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    observer_header o g gcflags -∗ miss_metadata interp (ptr cls) flags 1 -∗
    drop_budget t b -∗ destructor_slot (ptr cls) (td_self e) -∗
    runtime w None -∗ heap pool None -∗ controls z -∗ output_bytes void* original cell -∗
    WP call_three client (ptr y) (val_of_loc cell) dst {{ retry_result_at original cell y k w dst }}.
  Proof.
    iIntros (Haddr Hk Hclass Htuple Hy Hflag Hplain Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hb Hfirst Hretry) "Hclient Hdst Hcold Hwarm Hget Htable Hmalloc
      Hfree Hheader Hmeta Hbudget Hslot Hw Hpool Hctrl Hcell".
    iPoseProof (wp_client_tuple_retry_cold_at token γ η ptr outside resident effects o s g
      collecting word env c r t interp error_class mt e push original client make get a N table
      w y flags k cell gcflags pool z b dst Haddr Hk Hclass Htuple Hy Hflag Hplain Hgc Hrelease
      Hdrop Hrt Htls Hpush Hruntime Hbase Hn Hinc Hb with
      "Hclient Hdst Hcold Hwarm Hget Htable Hmalloc Hfree Hheader Hmeta Hbudget Hslot
       Hw Hpool Hctrl Hcell") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "H". iDestruct "H" as (written) "[Hdst H]".
    iExists written. iFrame "Hdst".
    iApply (retry_view r interp error_class combined (counted_owned γ ptr) _ _
      (attempt k y) _ pool w written v with "H").
    { apply witness_raised. left. exact (proj1 Hfirst). }
    iIntros (state Hstate) "Hresult".
    have Herr : witness_errors outside effects interp w state by destruct Hstate as [-> | ->].
    by iApply (cold_witness_refines_at token γ η ptr outside resident effects o g collecting word
      env c r t interp error_class mt e original w y flags k cell gcflags state z b v
      Hclass Herr with "Hresult").
  Qed.

  Definition retry_result := retry_result_at None.
  Definition wp_client_tuple_retry_cached_api := wp_client_tuple_retry_cached_api_at None.
  Definition wp_client_tuple_retry_cold_api := wp_client_tuple_retry_cold_api_at None.
End Projection.
