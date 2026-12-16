From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GC Memory Indexed Construction SequenceStorage SequenceProducts
  Result OccupiedTuple TupleObservation.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import OutputBytes Unary Binary Ternary Memory.
From SnakeEyes.CPython Require Import Increment SequenceCheck ListRuntime
  TupleCollectModel TupleCommit TuplePrivate TupleObserver GCTrackFrame
  CapsuleCheck CapsuleDrop CapsuleTuple CapsuleSetup LeafRegistration LeafRetirement
  LeafAddress CapsuleRegister GCControlState GCType GCHeader GCNewFrame ObjectDropType
  NoMemoryGuard ReserveState ReservePool ReserveHeap ReserveLink TransientGC
  CapsuleBuild CapsuleLinked MemoryTable MemoryApi MemoryGC ReserveRollback
  TuplePoolFrame TuplePushFrame TupleFreeFrame TupleVacantDrop TupleReturnCache
  TupleRollback TupleWitness TupleAlloc TupleMissStorage TupleMiss
  GenericSize GCNewVar InitFrame InitVar TupleGC TupleRaw.
From SnakeEyes.Examples.Construction Require Import Code Proof.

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
  Local Notation observed_code := (observed_functions_with o s g collecting word c r t interp).

  Variable e : tuple_drop.
  Variable push : tuple_push.

  Local Notation result := (witness_result_at token γ η ptr outside resident effects o g
    collecting word env c r t interp error_class mt e).

  (* The two constructors use one allocation service, initializer and
     runtime. Neither a second exception reserve nor a second allocator
     table is required to try the second allocation. *)
  Definition cold_witness_entries client a : iProp Σ :=
    (∃ make fill drop new cache alloc build var,
      ⌜tc_tls cache = thread_tls c ∧ tu_type alloc = ptr cls ∧ gv_gc var = g ∧
        header_code (gv_init var) = initialize_env g ∧ init_fixed (gv_init var) = initialize g⌝ ∗
      fntbl_entry client (impl_client_tuple_witness drop fill make) ∗
      fntbl_entry make (impl_client_tuple_new new) ∗
      miss_entries c cache alloc build var new (i2v 1 i64) 1 ∗
      observed_code fill a (removable_recovery env c r a g) ∗
      rollback_entries e push drop)%I.

  (* Either tuple creation fails outright, or the new address takes
     the place of the head of a one-element cache. Then success and
     cancellation both retain its 48-byte allocation ticket. *)
  Definition cold_witness_result_at original w y flags k cell gcflags pool z b v : iProp Σ :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗ output_bytes void* original cell ∗ runtime w None ∗ recovery pool ∗ controls z ∗
       observer_header o g gcflags ∗ miss_metadata interp (ptr cls) flags 1 ∗
       drop_budget t b ∗ destructor_slot (ptr cls) (td_self e)) ∨
     (∃ x, ⌜new_tuple_at effects w x ∧ outside x = 0%nat ∧ (ptr x).2 ≠ 0⌝ ∗
       instance_extent (ptr cls) tuple_layout ∗ tuple_ticket token 1 (ptr x) ∗
       result original w x y flags k cell gcflags pool (after_link z) b 1 NULL_loc v))%I.

  Theorem wp_client_tuple_witness_cold_at original client a N table w y flags k cell gcflags pool z b :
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
    cold_witness_entries client a -∗ fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    observer_header o g gcflags -∗ miss_metadata interp (ptr cls) flags 1 -∗
    drop_budget t b -∗ destructor_slot (ptr cls) (td_self e) -∗
    runtime w None -∗ heap pool None -∗ controls z -∗ output_bytes void* original cell -∗
    WP call_pair client (ptr y) cell
      {{ cold_witness_result_at original w y flags k cell gcflags pool z b }}.
  Proof.
    iIntros (Haddr Hk Hclass Htuple Hy Hflag Hplain Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hb) "Hentries #Htable #Hmalloc Hfree Hheader Hmeta
      Hbudget Hslot Hw Hpool Hctrl Hcell".
    have Hfirst : (allocations_count z + 1) ∈ i32.
    { change (-2^31 ≤ allocations_count z + 2 ≤ 2^31-1) in Hinc.
      change (-2^31 ≤ allocations_count z + 1 ≤ 2^31-1). lia. }
    have Hsecond : (allocations_count (after_link z) + 1) ∈ i32.
    { change (allocations_count z + 1 + 1 ∈ i32). by rewrite -Z.add_assoc. }
    iDestruct "Hentries" as (make fill drop new cache alloc build var (Hpop & Hty & Heq & Hinit & _))
      "(Hclient & Hmake & Hnew & Hfill & Hdrop)".
    iDestruct "Hfill" as "(Hsetup & Hfn & #Hreport & #Hschedule & #Halloc & Hreturn)".
    iAssert (tuple_alloc_services env c r t interp collecting word a var) as "Hservices".
    { rewrite /tuple_alloc_services Heq. by iFrame "#". }
    iApply (wp_tuple_witness with "Hclient").
    iApply (wp_forward_scalar i64 make new (i2v 1 i64) 1 _ eq_refl with "Hmake").
    iPoseProof (wp_tuple_miss env c r t interp error_class mt token collecting word cache
      alloc build var new a (i2v 1 i64) 1 flags (ptr cls) pool z N table Hpop Hty eq_refl
      ltac:(lia) Hplain ltac:(by rewrite Hinit -Hrt) Hfirst with
      "Hnew Hservices Htable Hmalloc Hmeta Hpool Hctrl") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[Hmeta [Hfail|Hok]]".
    - iDestruct "Hfail" as "(-> & Hheap & Hctrl)".
      iLeft. iSplit; first done. iLeft. iSplit; first done. by iFrame.
    - iDestruct "Hok" as (p [-> Hnz]) "(Hrecent & Hctrl & Hticket & Hblock)".
      iAssert (⌜∃ x, ptr x = p ∧ sequence_heap w !! x = None ∧ outside x = 0%nat⌝)%I
        as %(x & <- & Hfresh & Hout).
      { iDestruct "Hblock" as "(_ & Hlo & _)".
        by iApply (fresh_managed with "Hw Hlo"). }
      have Hnew : new_tuple_at effects w x := conj Hfresh Htuple.
      iRight. iExists (ptr x). iSplit; first done.
      iAssert (loc_in_bounds (ptr x) 0) as "#Harg".
      { iDestruct "Hblock" as "[#Hp _]". iApply (loc_in_bounds_shorten with "Hp"). lia. }
      iFrame "Harg".
      iDestruct "Hmeta" as "(Hflags & Hextent & Hcls & Hbucket)".
      iApply (wp_finish_witness_at token γ η ptr outside resident effects o s g collecting word
        env c r t interp error_class mt e push original fill drop a N table w x y flags k cell gcflags
        pool (after_link z) b 1 NULL_loc _ Haddr Hk Hclass Hnew Hout Hy Hflag Hgc
        (Hrelease x Hnew Hout) Hdrop Hrt Htls Hpush Hruntime Hbase
        ltac:(change (0 ≤ allocations_count z + 1); lia) Hsecond ltac:(lia) Hb Hnz with
        "[$Hsetup $Hfn $Hreport $Hschedule $Halloc $Hreturn] Hdrop Htable Hmalloc Hfree
         Hheader Hflags Hbudget Hslot Hcls Hbucket Hblock Hw Hrecent Hctrl Hcell").
      iIntros (v) "Hres". iRight. iExists x. iSplit; first done. by iFrame.
  Qed.

  Definition cold_witness_result := cold_witness_result_at None.
  Definition wp_client_tuple_witness_cold := wp_client_tuple_witness_cold_at None.
End Miss.
