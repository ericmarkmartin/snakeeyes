From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GC Memory Indexed Construction SequenceStorage SequenceProducts
  Result OccupiedTuple TupleObservation.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import OutputBytes Unary Binary Ternary Memory Binding SavedRetry.
From SnakeEyes.CPython Require Import Increment SequenceCheck ListRuntime
  TupleCollectModel TupleCommit TuplePrivate TupleObserver GCTrackFrame
  CapsuleCheck CapsuleDrop CapsuleTuple CapsuleSetup LeafRegistration LeafRetirement
  LeafAddress CapsuleRegister GCControlState GCType GCHeader GCNewFrame ObjectDropType
  NoMemoryGuard ReserveState ReservePool ReserveHeap ReserveLink TransientGC
  CapsuleBuild CapsuleLinked MemoryTable MemoryApi MemoryGC ReserveRollback
  TuplePoolFrame TuplePushFrame TupleFreeFrame TupleVacantDrop TupleReturnCache
  TupleRollback TupleObtain TuplePending TupleWitness ReserveTake ReserveRetry TupleRetry TupleWitnessCold
  TupleMiss TupleGC TupleRaw GenericSize.
From SnakeEyes.Examples.Construction Require Import Code Proof Retry.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Miss.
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

  Local Notation warm := (witness_entries o s g collecting word env c r t interp e push).
  Local Notation cold := (cold_witness_entries ptr effects o s g collecting word env c r
    t interp e push).
  Local Notation reply := (after_retry r interp error_class).

  Definition cold_attempt_at original w y flags k cell gcflags z b pool :=
    cold_witness_result_at token γ η ptr outside resident effects o g collecting word env c r
      t interp error_class mt e original w y flags k cell gcflags pool z b.

  (* A tuple allocation failure leaves an empty bucket, so the retry
     can make another request. After a capsule allocation failure, the
     retry starts with the exact cached address and its original ticket. *)
  Theorem wp_client_tuple_retry_cold_at original client make get a N table w y flags k cell gcflags pool z b dst :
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
    fntbl_entry client (impl_client_tuple_retry get make) -∗ saved_cell dst None -∗
    cold make a -∗ warm make a -∗ take_entries c get -∗
    fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    observer_header o g gcflags -∗ miss_metadata interp (ptr cls) flags 1 -∗
    drop_budget t b -∗ destructor_slot (ptr cls) (td_self e) -∗
    runtime w None -∗ heap pool None -∗ controls z -∗ output_bytes void* original cell -∗
    WP call_three client (ptr y) (val_of_loc cell) dst
      {{ v, ∃ written, saved_cell dst written ∗
        reply (cold_attempt_at original w y flags k cell gcflags z b) pool written v }}.
  Proof.
    iIntros (Haddr Hk Hclass Htuple Hy Hflag Hplain Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hb) "Hclient Hdst #Hcold Hwarm Hget #Htable #Hmalloc #Hfree
      Hheader Hmeta Hbudget Hslot Hw Hpool Hctrl Hcell".
    iApply (wp_retry_body with "Hclient Hdst").
    iPoseProof (wp_client_tuple_witness_cold_at token γ η ptr outside resident effects o s g
      collecting word env c r t interp error_class mt e push original make a N table w y flags k
      cell gcflags pool z b Haddr Hk Hclass Htuple Hy Hflag Hplain Hgc Hrelease
      Hdrop Hrt Htls Hpush Hruntime Hbase Hn Hinc Hb with
      "Hcold Htable Hmalloc Hfree Hheader Hmeta Hbudget Hslot Hw Hpool Hctrl Hcell")
      as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Hfail|Hgot]".
    - iDestruct "Hfail" as "(-> & Hcell & Hw & Hpending & Hctrl & Hheader & Hmeta & Hbudget & Hslot)".
      iApply (retry_recovered with "Hget Hpending"). iIntros "Hpool".
      by iApply (wp_client_tuple_witness_cold_at token γ η ptr outside resident effects o s g
        collecting word env c r t interp error_class mt e push original make a N table w y flags k
        cell gcflags (consume_reserve pool) z b Haddr Hk Hclass Htuple Hy Hflag Hplain Hgc Hrelease
        Hdrop Hrt Htls Hpush Hruntime Hbase Hn Hinc Hb with
        "Hcold Htable Hmalloc Hfree Hheader Hmeta Hbudget Hslot Hw Hpool Hctrl Hcell").
    - iDestruct "Hgot" as (x (Hnew & Hout & Hnz)) "(Hextent & Hticket & Hres)".
      have Hsecond : (allocations_count (after_link z) + 1) ∈ i32.
      { change (allocations_count z + 1 + 1 ∈ i32). by rewrite -Z.add_assoc. }
      iPoseProof (retry_cached_result_at token γ η ptr outside resident effects o s g
        collecting word env c r t interp error_class mt e push original make get a N table w x y flags
        k cell gcflags pool (after_link z) b 1 NULL_loc v Haddr Hk Hclass Hnew Hout Hy Hflag
        Hgc (Hrelease x Hnew Hout) Hdrop Hrt Htls Hpush Hruntime Hbase
        ltac:(change (0 ≤ allocations_count z + 1); lia) Hsecond ltac:(lia) Hb with
        "Hwarm Hget Htable Hmalloc Hfree Hres") as "H".
      iApply (retry_frame with "H"). iIntros (state result) "Hresult".
      iRight. iExists x. iSplit; first done. by iFrame.
  Qed.

  Definition cold_attempt := cold_attempt_at None.
  Definition wp_client_tuple_retry_cold := wp_client_tuple_retry_cold_at None.
End Miss.
