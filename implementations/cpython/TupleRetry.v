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
  TupleRollback TupleObtain TuplePending TupleWitness ReserveTake ReserveRetry.
From SnakeEyes.Examples.Construction Require Import Code Proof Retry.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Retry.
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

  Local Notation entries := (witness_entries o s g collecting word env c r t interp e push).
  Local Notation reply := (after_retry r interp error_class).

  Definition cached_attempt_at original w x y flags k cell gcflags z b count next pool :=
    witness_result_at token γ η ptr outside resident effects o g collecting word env c r
      t interp error_class mt e original w x y flags k cell gcflags pool z b count next.

  (* A capsule failure returns exactly the bucket needed for the next
     attempt. The getter transfers its exception before any new call.
     In particular the second tuple comes from the same address. *)
  Lemma retry_cached_result_at original make get a N table w x y flags k cell gcflags pool z b count next v :
    address_supply ptr outside w -> ty = ptr k ->
    is_class (sequence_heap w) k -> new_tuple_at effects w x -> outside x = 0%nat ->
    live (sequence_heap w) y -> feature flags (1 ≪ 26) = true -> plain_gc_flags gcflags ->
    permits_retirement outside effects w x y k ->
    cap_runtime d = rt -> rt = runtime_global (initialize_env g) ->
    gc_tls (cap_control d) = thread_tls c ->
    push_tls push = thread_tls c -> td_runtime e = rt -> push_base push = ptr cls ->
    0 ≤ allocations_count z -> (allocations_count z + 1) ∈ i32 ->
    1 ≤ count ≤ 2000 -> 50 < b ->
    entries make a -∗ take_entries c get -∗ fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    cached_attempt_at original w x y flags k cell gcflags z b count next pool v -∗
    retry_calls (call_pair make (ptr y) cell) get
      (reply (cached_attempt_at original w x y flags k cell gcflags z b count next) pool) v.
  Proof.
    iIntros (Haddr Hk Hclass Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hcount Hb) "Hentries Hget Htable Hmalloc Hfree
      (Hheader & Hflags & Hbudget & Hslot & [Hfail|Hok])".
    - iDestruct "Hfail" as "(-> & Hcell & Hw & Hpending & Hctrl & Hcache)".
      iApply (retry_recovered with "Hget Hpending"). iIntros "Hpool".
      by iApply (wp_client_tuple_witness_at token γ η ptr outside resident effects o s g
        collecting word env c r t interp error_class mt e push original make a N table
        w x y flags k cell gcflags (consume_reserve pool) z b count next
        Haddr Hk Hclass Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
        Hruntime Hbase Hn Hinc Hcount Hb with
        "Hentries Htable Hmalloc Hfree Hheader Hflags Hbudget Hslot Hcache Hw Hpool Hctrl Hcell").
    - iAssert (⌜v = val_of_loc (ptr x) ∧ (ptr x).2 ≠ 0⌝)%I as %[-> Hnz].
      { iDestruct "Hok" as (old Hfacts) "_". iPureIntro. by destruct Hfacts as (-> & ? & _). }
      iAssert (loc_in_bounds (ptr x) 0) as "#Hp".
      { iDestruct "Hok" as (old) "(_ & [_ [#Hp _]] & _)".
        iApply (loc_in_bounds_shorten with "Hp"). lia. }
      iApply (retry_completed r interp error_class _ _ _ _ _ Hnz with "Hp").
      iFrame "Hheader Hflags Hbudget Hslot". by iRight.
  Qed.

  Theorem wp_client_tuple_retry_cached_at original client make get a N table w x y flags k cell gcflags pool z b count next dst :
    address_supply ptr outside w -> ty = ptr k ->
    is_class (sequence_heap w) k -> new_tuple_at effects w x -> outside x = 0%nat ->
    live (sequence_heap w) y -> feature flags (1 ≪ 26) = true -> plain_gc_flags gcflags ->
    permits_retirement outside effects w x y k ->
    cap_runtime d = rt -> rt = runtime_global (initialize_env g) ->
    gc_tls (cap_control d) = thread_tls c ->
    push_tls push = thread_tls c -> td_runtime e = rt -> push_base push = ptr cls ->
    0 ≤ allocations_count z -> (allocations_count z + 1) ∈ i32 ->
    1 ≤ count ≤ 2000 -> 50 < b ->
    fntbl_entry client (impl_client_tuple_retry get make) -∗ saved_cell dst None -∗
    entries make a -∗ take_entries c get -∗ fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    observer_header o g gcflags -∗ type_flags (ptr cls) flags -∗
    drop_budget t b -∗ destructor_slot (ptr cls) (td_self e) -∗
    witness_cache ptr effects interp x count next -∗ runtime w None -∗ heap pool None -∗
    controls z -∗ output_bytes void* original cell -∗
    WP call_three client (ptr y) (val_of_loc cell) dst
      {{ v, ∃ written, saved_cell dst written ∗
        reply (cached_attempt_at original w x y flags k cell gcflags z b count next) pool written v }}.
  Proof.
    iIntros (Haddr Hk Hclass Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hcount Hb) "Hclient Hdst #Hentries Hget #Htable #Hmalloc #Hfree
      Hheader Hflags Hbudget Hslot Hcache Hw Hpool Hctrl Hcell".
    iApply (wp_retry_body with "Hclient Hdst").
    iPoseProof (wp_client_tuple_witness_at token γ η ptr outside resident effects o s g
      collecting word env c r t interp error_class mt e push original make a N table
      w x y flags k cell gcflags pool z b count next
      Haddr Hk Hclass Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hcount Hb with
      "Hentries Htable Hmalloc Hfree Hheader Hflags Hbudget Hslot Hcache Hw Hpool Hctrl Hcell")
      as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "H".
    by iApply (retry_cached_result_at original make get a N table w x y flags k cell gcflags pool z b count next v
      Haddr Hk Hclass Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hcount Hb with "Hentries Hget Htable Hmalloc Hfree H").
  Qed.

  Definition cached_attempt := cached_attempt_at None.
  Definition retry_cached_result := retry_cached_result_at None.
  Definition wp_client_tuple_retry_cached := wp_client_tuple_retry_cached_at None.
End Retry.
