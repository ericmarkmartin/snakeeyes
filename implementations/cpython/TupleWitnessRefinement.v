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
  TuplePushFrame TupleFreeFrame TupleVacantDrop TupleWitness ReferenceCounts.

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

  Local Notation combined := (list_runtime token γ η ptr outside resident heap).
  Local Notation result := (witness_result_at token γ η ptr outside resident effects o g
    collecting word env c r t interp error_class mt e).

  (* The portable view keeps the output cell, the published row and
     the caller's root on success. Failure exposes the same exception
     through the ordinary runtime, after cancellation has finished. *)
  Definition witness_post_at original w k y cell :=
    build_result (storage_construction effects) (withdraw effects) (witness_step effects w k y)
      combined (counted_owned γ ptr) TuplePayload [y] (output_bytes void* original cell)
      (λ x, observed ptr cell y ∗ tuple_row γ η ptr effects x [y])%I w.

  Lemma witness_refines_at original w x y flags k cell gcflags pool z b count next v :
    is_class (sequence_heap w) k -> new_tuple_at effects w x ->
    let mid := one_hole effects w x in
    on_build_error effects AllocationFailed mid (selected_error interp pool) mid ->
    result original w x y flags k cell gcflags pool z b count next v -∗ witness_post_at original w k y cell v.
  Proof.
    iIntros (Hclass [Hfresh Hcls] mid Herr) "(_ & _ & _ & _ & [Herr | Hok])".
    - iDestruct "Herr" as "(-> & Hcell & Hw & Hheap & _)".
      iExists (Raised (selected_error interp pool)), w. iSplit.
      { iPureIntro. apply witness_raised. right. by exists x. }
      iFrame "Hcell". iSplit; first by iPureIntro; apply val_to_of_loc.
      rewrite separate_reserve. iFrame "Hw". by iExists (consume_reserve pool).
    - iDestruct "Hok" as (old (-> & Hnz & Hold & Hx & Hy & Hevent))
        "(Hrow & Hroot & Hobs & _ & Hw & Hheap & _)".
      set last := remove_leaf old (stage (add_leaf old k w) x [y]).
      iExists (Returned x), (copied effects last TuplePayload x [y]). iSplit.
      { iPureIntro. apply witness_returned. split; first done. split; first done.
        exists old, last. split; first done. split; first done. split; first done.
        split; first done. split; first done. split; last done. exact (complete_row effects (add_leaf old k w) x [y]). }
      iFrame "Hobs Hrow". iSplitL "Hroot".
      { iExists (ptr x). iSplit; first by rewrite /pointer_value val_to_of_loc. by iFrame. }
      rewrite separate_reserve. iFrame "Hw". by iExists (tracked_pool pool (ptr x)).
  Qed.

  Theorem wp_client_tuple_witness_api_at original client a N table w x y flags k cell gcflags pool z b count next :
    address_supply ptr outside w -> ty = ptr k ->
    is_class (sequence_heap w) k -> new_tuple_at effects w x -> outside x = 0%nat ->
    live (sequence_heap w) y -> feature flags (1 ≪ 26) = true -> plain_gc_flags gcflags ->
    permits_retirement outside effects w x y k ->
    cap_runtime d = rt -> rt = runtime_global (initialize_env g) ->
    gc_tls (cap_control d) = thread_tls c ->
    push_tls push = thread_tls c -> td_runtime e = rt -> push_base push = ptr cls ->
    0 ≤ allocations_count z -> (allocations_count z + 1) ∈ i32 ->
    1 ≤ count ≤ 2000 -> 50 < b ->
    on_build_error effects AllocationFailed (one_hole effects w x) (selected_error interp pool)
      (one_hole effects w x) ->
    witness_entries o s g collecting word env c r t interp e push client a -∗
    fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    observer_header o g gcflags -∗ type_flags (ptr cls) flags -∗
    drop_budget t b -∗ destructor_slot (ptr cls) (td_self e) -∗
    witness_cache ptr effects interp x count next -∗ runtime w None -∗ heap pool None -∗
    controls z -∗ output_bytes void* original cell -∗
    WP call_pair client (ptr y) cell
      {{ witness_post_at original w k y cell }}.
  Proof.
    iIntros (Haddr Hk Hcls Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hcount Hb Herr) "Hentries Htable Hmalloc Hfree Hheader Hflags
      Hbudget Hslot Hcache Hw Hpool Hctrl Hcell".
    iPoseProof (wp_client_tuple_witness_at token γ η ptr outside resident effects o s g
      collecting word env c r t interp error_class mt e push original client a N table
      w x y flags k cell gcflags pool z b count next
      Haddr Hk Hcls Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hcount Hb with
      "Hentries Htable Hmalloc Hfree Hheader Hflags Hbudget Hslot Hcache Hw Hpool Hctrl Hcell")
      as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hresult".
    by iApply (witness_refines_at original _ _ _ _ _ _ _ _ _ _ _ _ _ Hcls Hnew Herr with "Hresult").
  Qed.

  Definition witness_post := witness_post_at None.
  Definition witness_refines := witness_refines_at None.
  Definition wp_client_tuple_witness_api := wp_client_tuple_witness_api_at None.
End Refinement.
