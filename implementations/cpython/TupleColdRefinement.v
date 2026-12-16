From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GC Memory Indexed Construction SequenceStorage SequenceProducts
  Result OccupiedTuple TupleObservation TupleWitness.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import OutputBytes Binary Memory FallibleBuild Binding.
From SnakeEyes.CPython Require Import SequenceCheck ListRuntime TupleCollectModel
  TupleCommit TupleObserver GCTrackFrame CapsuleCheck CapsuleDrop CapsuleTuple CapsuleSetup
  LeafRegistration LeafRetirement LeafAddress CapsuleRegister GCControlState GCType
  GCHeader GCNewFrame ObjectDropType NoMemoryGuard ReserveState ReservePool ReserveHeap
  ReserveLink CapsuleBuild MemoryTable MemoryApi MemoryGC ReserveRollback
  TuplePushFrame TupleFreeFrame TupleVacantDrop TupleWitness ReferenceCounts
  TupleMiss TupleWitnessCold TupleWitnessRefinement.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Refinement.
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
  Local Notation stage := (OccupiedTuple.complete effects).

  Variable e : tuple_drop.
  Variable push : tuple_push.

  Local Notation result := (cold_witness_result_at token γ η ptr outside resident effects o g
    collecting word env c r t interp error_class mt e).
  Local Notation post := (witness_post_at token γ η ptr outside resident effects env c r
    t interp error_class mt).

  (* The same exception object can be raised at two different points.
     The first allocation fails in w. The second fails while the
     private builder still owns its empty slot. *)
  Definition witness_errors w pool :=
    on_build_error effects AllocationFailed w (selected_error interp pool) w ∧
    ∀ x, new_tuple_at effects w x -> outside x = 0%nat ->
      let mid := one_hole effects w x in
      on_build_error effects AllocationFailed mid (selected_error interp pool) mid.

  Lemma cold_witness_refines_at original w y flags k cell gcflags pool z b v :
    is_class (sequence_heap w) k -> witness_errors w pool ->
    result original w y flags k cell gcflags pool z b v -∗ post original w k y cell v.
  Proof.
    iIntros (Hclass [Hfirst Hsecond]) "[Hfail|Hallocated]".
    - iDestruct "Hfail" as "(-> & Hcell & Hw & Hheap & _)".
      iExists (Raised (selected_error interp pool)), w. iSplit.
      { iPureIntro. apply witness_raised. by left. }
      iFrame "Hcell". iSplit; first by iPureIntro; apply val_to_of_loc.
      rewrite separate_reserve. iFrame "Hw". by iExists (consume_reserve pool).
    - iDestruct "Hallocated" as (x (Hnew & Hout & _)) "(_ & _ & Hresult)".
      by iApply (witness_refines_at token γ η ptr outside resident effects o g collecting word
        env c r t interp error_class mt e original w x y flags k cell gcflags pool (after_link z)
        b 1 NULL_loc v Hclass Hnew (Hsecond x Hnew Hout) with "Hresult").
  Qed.

  Theorem wp_client_tuple_witness_cold_api_at original client a N table w y flags k cell gcflags pool z b :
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
    witness_errors w pool ->
    cold_witness_entries ptr effects o s g collecting word env c r t interp e push client a -∗
    fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    observer_header o g gcflags -∗ miss_metadata interp (ptr cls) flags 1 -∗
    drop_budget t b -∗ destructor_slot (ptr cls) (td_self e) -∗
    runtime w None -∗ heap pool None -∗ controls z -∗ output_bytes void* original cell -∗
    WP call_pair client (ptr y) cell
      {{ post original w k y cell }}.
  Proof.
    iIntros (Haddr Hk Hclass Htuple Hy Hflag Hplain Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hb Herr) "Hentries Htable Hmalloc Hfree Hheader Hmeta
      Hbudget Hslot Hw Hpool Hctrl Hcell".
    iPoseProof (wp_client_tuple_witness_cold_at token γ η ptr outside resident effects o s g
      collecting word env c r t interp error_class mt e push original client a N table w y flags k
      cell gcflags pool z b Haddr Hk Hclass Htuple Hy Hflag Hplain Hgc Hrelease
      Hdrop Hrt Htls Hpush Hruntime Hbase Hn Hinc Hb with
      "Hentries Htable Hmalloc Hfree Hheader Hmeta Hbudget Hslot Hw Hpool Hctrl Hcell")
      as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hresult".
    by iApply (cold_witness_refines_at original _ _ _ _ _ _ _ _ _ _ Hclass Herr with "Hresult").
  Qed.

  Definition cold_witness_refines := cold_witness_refines_at None.
  Definition wp_client_tuple_witness_cold_api := wp_client_tuple_witness_cold_api_at None.
End Refinement.
