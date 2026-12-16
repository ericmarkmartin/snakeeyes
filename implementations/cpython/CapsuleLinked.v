From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects GC Memory Indexed Construction SequenceStorage
  Result OccupiedTuple TupleObservation.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import OutputBytes Unary Binary Ternary Indexed Array Reference Memory.
From SnakeEyes.CPython Require Import Increment Immortal SequenceCheck ReservePool ListRows ListRuntime
  TupleCollectModel TupleCommit TuplePrivate TupleSetFrame TupleSet TupleFill TuplePublish
  DropContinuation TupleReentry TupleDisplace IndexError IndexReadApi TupleObserver
  GCLinks GCTrackFrame GCTrack GCDeleteFrame GCDeleteCount CapsuleCheck CapsuleObserve
  CapsuleStorage CapsuleDrop LeafCounts LeafRetirement LastReference TupleLast CapsuleTuple
  CapsuleClients CapsuleInstall ReferenceCode LastRetain CapsuleSetup
  GCType GCHeader CapsuleMemory CapsuleInit CapsuleHeap
  LeafRegistration LeafAddress CapsuleRegister GCControlState GCNewFrame GCNew GCReference ObjectDropType
  NoMemoryGuard ReserveState ReserveHeap ReserveLink TransientGC
  CapsuleBuild CapsuleNew CapsuleReserved GCAllocFrame MemoryTable MemoryFrame MemoryApi MemoryGC
  ReserveAllocation.
From SnakeEyes.Examples.Construction Require Import Code Proof.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Linked.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident (λ _ _, emp%I)).
  Implicit Types (w mid : sequence_world Id) (x old y k : Id) (xs ys : list Id) (flags : Z).
  Variable o : tuple_observer.
  Local Notation building := (private_tuple γ ptr outside effects).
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
  Local Notation free := (object_free (cap_delete d)).
  Local Notation post := (setup_result token γ η ptr outside resident effects o g
    collecting word env c r t interp error_class mt).

  Definition observed_functions_with client a (recovery : iProp Σ) : iProp Σ :=
    (setup_functions o s ∗
     (∃ make drop msg alloc,
       fntbl_entry client (observer_body o s make drop) ∗
       fntbl_entry make (cap_new service msg alloc) ∗ gc_new_entries g alloc) ∗
     recovery ∗
     (∃ sched b get_type, link_service c t interp collecting word a sched b get_type) ∗
     fntbl_entry (object_malloc a) (memory_body rt ObjectDomain MallocOp) ∗
     fntbl_entry free (memory_body rt ObjectDomain FreeOp))%I.

  Definition observed_functions client a :=
    observed_functions_with client a
      (∃ xdec dec inc init, recovery_code env c r a g xdec dec inc init)%I.

  (* Construction and reclamation consult the same allocator table.
     Its two configured callbacks are the remaining storage interface.
     The generated destructor executes synchronously inside the second
     SetItem, while the caller still owns the output cell. *)
  Theorem wp_client_observed_fill_at original (F : iProp Σ) client a N table w x y flags k cell gcflags pool z :
    address_supply ptr outside w -> ty = ptr k ->
    is_class (sequence_heap w) k -> new_tuple_at effects w x -> live (sequence_heap w) y ->
    feature flags (1 ≪ 26) = true -> plain_gc_flags gcflags ->
    permits_retirement outside effects w x y k ->
    cap_runtime d = rt -> rt = runtime_global (initialize_env g) ->
    gc_tls (cap_control d) = thread_tls c ->
    0 ≤ allocations_count z -> (allocations_count z + 1) ∈ i32 ->
    observed_functions_with client a
      (prepared_recovery env c r t interp error_class mt a g pool F) -∗
    fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    observer_header o g gcflags -∗ type_flags (ptr cls) flags -∗
    building x [None] -∗ runtime w None -∗ controls z -∗ output_bytes void* original cell -∗
    WP call_three client (ptr x) (val_of_loc (ptr y)) cell
      {{ setup_result_at token γ η ptr outside resident effects o g collecting word
        env c r t interp error_class mt original F w x y flags k cell gcflags pool z }}.
  Proof.
    iIntros (Haddr Hk Hcls Hnew Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hn Hinc)
      "(Hsetup & Hcreate & Hreport & Hschedule & Hmalloc & Hfree)
       #Htable Halloc Hrelease (Hdata & Hslot & Halive) Hflags Hb Hw Hctrl Hcell".
    iDestruct "Hcreate" as (make drop msg alloc) "(Hfn & Hmake & Hnew)".
    iDestruct "Hschedule" as (sched b get_type) "Hschedule".
    iAssert (loc_in_bounds (ptr x) 0) as "#Hx".
    { iDestruct "Hb" as "(_ & #Hbound & _)". iApply (loc_in_bounds_shorten with "Hbound"). lia. }
    iPoseProof (wp_free_api with "Hfree Htable Hrelease") as "Hreturn".
    iApply (wp_setup_from_new_at token γ η ptr outside resident effects o s g
      collecting word env c r t interp error_class mt original F client make drop w x y flags k cell gcflags pool z
      Haddr Hk Hcls Hnew Hy Hflag Hgc Hrelease (eq_trans Hdrop Hrt) Htls Hn with
      "Hfn [$Hsetup $Hreturn] Hflags Hb Hw Hcell Hslot Halive").
    by iApply (wp_capsule_prepared token collecting word env c r t interp error_class mt
      service make msg alloc gcflags (ptr x) NULL_loc NULL_loc
      a g F sched b get_type pool z N table Hgc Hinc with
      "Hmake Hx Hnew Hdata Hreport Hschedule Hmalloc Htable Halloc Hctrl").
  Qed.

  Definition wp_client_observed_fill_with := wp_client_observed_fill_at None.

  Theorem wp_client_observed_fill client a N table w x y flags k cell gcflags pool z :
    address_supply ptr outside w -> ty = ptr k ->
    is_class (sequence_heap w) k -> new_tuple_at effects w x -> live (sequence_heap w) y ->
    feature flags (1 ≪ 26) = true -> plain_gc_flags gcflags ->
    permits_retirement outside effects w x y k ->
    cap_runtime d = rt -> rt = runtime_global (initialize_env g) ->
    gc_tls (cap_control d) = thread_tls c ->
    0 ≤ allocations_count z -> (allocations_count z + 1) ∈ i32 ->
    observed_functions client a -∗ fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    observer_header o g gcflags -∗ type_flags (ptr cls) flags -∗
    building x [None] -∗ runtime w None -∗ heap pool None -∗ controls z -∗ cell ↦|void*| -∗
    WP call_three client (ptr x) (val_of_loc (ptr y)) cell
      {{ post w x y flags k cell gcflags pool z }}.
  Proof.
    iIntros (Haddr Hk Hcls Hnew Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hn Hinc)
      "(Hsetup & Hcreate & Hreport & Hschedule & Hmalloc & Hfree)
       Htable Halloc Hrelease Hheader Hflags Hb Hw Hpool Hctrl Hcell".
    iDestruct "Hreport" as (xdec dec inc init) "Hreport".
    iPoseProof (prepare_recovery with "Hreport Hpool") as "Hready".
    iApply (wp_client_observed_fill_with (recovered env c r t interp error_class mt pool)
      client a N table w x y flags k cell gcflags pool z
      Haddr Hk Hcls Hnew Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hn Hinc with
      "[Hsetup Hcreate Hready Hschedule Hmalloc Hfree]
       Htable Halloc Hrelease Hheader Hflags Hb Hw Hctrl Hcell").
    by iFrame.
  Qed.
End Linked.
