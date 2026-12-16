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
  TupleRollback TupleObtain TuplePending.
From SnakeEyes.Examples.Construction Require Import Code Proof.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Witness.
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
  Local Notation recovery := (recovered env c r t interp error_class mt).
  Local Notation pending := (pending_removal env c r t interp error_class mt).
  Local Notation observed_code := (observed_functions_with o s g collecting word c r t interp).
  Local Notation stage := (OccupiedTuple.complete effects).

  Variable e : tuple_drop.
  Variable push : tuple_push.

  Definition witness_entries client a : iProp Σ :=
    (∃ make fill drop new cache alloc build,
      ⌜tc_tls cache = thread_tls c⌝ ∗
      fntbl_entry client (impl_client_tuple_witness drop fill make) ∗
      fntbl_entry make (impl_client_tuple_new new) ∗
      obtain_entries cache alloc build c rt new ∗
      observed_code fill a (removable_recovery env c r a g) ∗
      rollback_entries e push drop)%I.

  Definition witness_cache x count next :=
    (low_count (ptr cls) (max_int u32) ∗ tuple_bucket_cells interp 1 count (ptr x) ∗
      cached_tuple_block (ptr x) (ptr cls) 1 next)%I.

  Definition witness_result_at original w x y flags k cell gcflags pool z b count next v : iProp Σ :=
    (observer_header o g gcflags ∗ type_flags (ptr cls) flags ∗ drop_budget t b ∗
      destructor_slot (ptr cls) (td_self e) ∗
      ((⌜v = val_of_loc NULL_loc⌝ ∗ output_bytes void* original cell ∗ runtime w None ∗ recovery pool ∗
        controls z ∗ witness_cache x count next) ∨
       (∃ old, let allocated := add_leaf old k w in
         let after := remove_leaf old (stage allocated x [y]) in
         ⌜v = val_of_loc (ptr x) ∧ (ptr x).2 ≠ 0 ∧ sequence_heap w !! old = None ∧
            old ≠ x ∧ old ≠ y ∧ observed_replacement effects allocated x old y after⌝ ∗
         tuple_row γ η ptr effects x [y] ∗ root γ x ∗ observed ptr cell y ∗ retired γ old ∗
         runtime (copied effects after TuplePayload x [y]) None ∗
         heap (tracked_pool pool (ptr x)) None ∗ controls (after_transient z) ∗
         tuple_bucket_cells interp 1 (count-1) next)))%I.

  Lemma witness_builder x :
    building x [None] ⊣⊢ ⌜outside x = 0%nat⌝ ∗
      low_count (ptr cls) (max_int u32) ∗ cleared_tuple_block (ptr x) (ptr cls) 1.
  Proof.
    iSplit.
    - iIntros "($ & Hb & Hlo & Hhi & Htype & Hsize & $ & Hslot & _)".
      iFrame "Hb Hlo Hhi Htype Hsize". done.
    - iIntros "(%Hout & Hcls & Hb & Hlo & Hhi & Htype & Hsize & Hslot)".
      by iApply (tuple_vacant γ ptr outside effects x 1 ltac:(lia) Hout with
        "Hb Hlo Hhi Htype Hsize Hcls Hslot").
  Qed.

  (* From this point on a popped tuple and a newly allocated tuple
     have the same initialized slots, generation links and cleanup code. *)
  Lemma wp_finish_witness_at original fill drop a N table w x y flags k cell gcflags pool z b count next (Φ : val -> iProp Σ) :
    address_supply ptr outside w -> ty = ptr k ->
    is_class (sequence_heap w) k -> new_tuple_at effects w x -> outside x = 0%nat ->
    live (sequence_heap w) y -> feature flags (1 ≪ 26) = true -> plain_gc_flags gcflags ->
    permits_retirement outside effects w x y k ->
    cap_runtime d = rt -> rt = runtime_global (initialize_env g) ->
    gc_tls (cap_control d) = thread_tls c ->
    push_tls push = thread_tls c -> td_runtime e = rt -> push_base push = ptr cls ->
    0 ≤ allocations_count z -> (allocations_count z + 1) ∈ i32 ->
    1 ≤ count ≤ 2000 -> 50 < b ->
    (ptr x).2 ≠ 0 ->
    observed_code fill a (removable_recovery env c r a g) -∗ rollback_entries e push drop -∗
    fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    observer_header o g gcflags -∗ type_flags (ptr cls) flags -∗
    drop_budget t b -∗ destructor_slot (ptr cls) (td_self e) -∗
    low_count (ptr cls) (max_int u32) -∗
    tuple_bucket_cells interp 1 (count-1) next -∗ cleared_tuple_block (ptr x) (ptr cls) 1 -∗
    runtime w None -∗ recently_tracked env c r t interp error_class mt pool (ptr x) -∗
    controls z -∗ output_bytes void* original cell -∗
    (∀ v, witness_result_at original w x y flags k cell gcflags pool z b count next v -∗ Φ v) -∗
    WP call_three fill (ptr x) (val_of_loc (ptr y)) cell {{ status,
      (⌜status = i2v 0 i32⌝ ∗ Φ (val_of_loc (ptr x))) ∨
      (⌜status = i2v (-1) i32⌝ ∗ WP call_ptr drop (ptr x) {{ _, Φ (val_of_loc NULL_loc) }}) }}.
  Proof.
    iIntros (Haddr Hk Hclass Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hcount Hb Hnz) "Hfill Hdrop Htable Hmalloc Hfree Hheader Hflags
      Hbudget Hslot Hcls Hbucket Hblock Hw Hrecent Hctrl Hcell Hdone".
    iAssert (building x [None]) with "[Hcls Hblock]" as "Hbuild".
    { rewrite witness_builder. by iFrame. }
    iDestruct "Hfill" as "(Hsetup & Hfn & Hreport & Hschedule & Halloc & Hreturn)".
    iPoseProof (prepare_removal with "Hreport Hrecent") as "Hready".
    iPoseProof (wp_client_observed_fill_at token γ η ptr outside resident effects o s g
      collecting word env c r t interp error_class mt original (pending pool (ptr x)) fill a N table
      w x y flags k cell gcflags (tracked_pool pool (ptr x)) z
      Haddr Hk Hclass Hnew Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hn Hinc with
      "[$Hsetup $Hfn $Hready $Hschedule $Halloc $Hreturn]
       Htable Hmalloc Hfree Hheader Hflags Hbuild Hw Hctrl Hcell") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun").
    iIntros (status) "[Hheader [Herr | Hok]]".
    - iDestruct "Herr" as "(-> & Hflags & Hbuild & Hcell & Hw & Hpending & Hctrl)".
      iModIntro. iRight. iSplit; first done.
      iEval (rewrite witness_builder) in "Hbuild".
      iDestruct "Hbuild" as "(_ & Hcls & Hblock)".
      iEval (rewrite -Hbase) in "Hslot Hcls Hblock".
      iPoseProof (wp_cancel_pending env c r t interp error_class mt e push drop
        (ptr x) 1 count next b pool Hpush Hruntime ltac:(lia) Hcount Hb
        with "Hdrop Hpending Hbudget Hslot Hcls Hbucket Hblock") as "Hrun".
      iApply (wp_wand with "Hrun").
      iIntros (u) "(Hrecovered & Hbudget & Hslot & Hcls & Hbucket & Hblock)".
      iEval (rewrite Hbase) in "Hslot Hcls Hblock".
      iApply "Hdone". iFrame "Hheader Hflags Hbudget Hslot". iLeft. iSplit; first done.
      iFrame "Hcell Hw Hrecovered Hctrl". by iFrame.
    - iDestruct "Hok" as (old (-> & Hfresh & Hx & Hy' & Hevent))
        "((Hflags & Hready & Hroot) & Hobserved & Hretired & Hw & Hheap & Hctrl)".
      iMod (publish_ready_tuple token γ η ptr outside resident (λ _ _, emp%I) effects
        with "Hready Hroot Hw") as "(Hrow & Hroot & Hw)".
      iModIntro. iLeft. iSplit; first done. iApply "Hdone".
      iFrame "Hheader Hflags Hbudget Hslot".
      iRight. iExists old. iSplit; first done.
      iFrame "Hrow Hroot Hobserved Hretired Hw Hheap Hctrl Hbucket".
  Qed.

  (* The generated wrapper obtains the tuple itself. A failed capsule
     allocation leaves the same cached tuple available to a future
     caller, even if the error had to be inserted after the tuple. *)
  Theorem wp_client_tuple_witness_at original client a N table w x y flags k cell gcflags pool z b count next :
    address_supply ptr outside w -> ty = ptr k ->
    is_class (sequence_heap w) k -> new_tuple_at effects w x -> outside x = 0%nat ->
    live (sequence_heap w) y -> feature flags (1 ≪ 26) = true -> plain_gc_flags gcflags ->
    permits_retirement outside effects w x y k ->
    cap_runtime d = rt -> rt = runtime_global (initialize_env g) ->
    gc_tls (cap_control d) = thread_tls c ->
    push_tls push = thread_tls c -> td_runtime e = rt -> push_base push = ptr cls ->
    0 ≤ allocations_count z -> (allocations_count z + 1) ∈ i32 ->
    1 ≤ count ≤ 2000 -> 50 < b ->
    witness_entries client a -∗ fixed_allocator N rt ObjectDomain table -∗
    malloc_callback (aligned_ticket token) ObjectDomain table -∗
    free_callback token ObjectDomain table -∗
    observer_header o g gcflags -∗ type_flags (ptr cls) flags -∗
    drop_budget t b -∗ destructor_slot (ptr cls) (td_self e) -∗
    witness_cache x count next -∗ runtime w None -∗ heap pool None -∗
    controls z -∗ output_bytes void* original cell -∗
    WP call_pair client (ptr y) cell
      {{ witness_result_at original w x y flags k cell gcflags pool z b count next }}.
  Proof.
    iIntros (Haddr Hk Hclass Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hcount Hb) "Hentries Htable Hmalloc Hfree Hheader Hflags
      Hbudget Hslot (Hcls & Hbucket & Hblock) Hw Hpool Hctrl Hcell".
    iDestruct "Hentries" as (make fill drop new cache alloc build Hpop)
      "(Hclient & Hmake & Hnew & Hfill & Hdrop)".
    iApply (wp_tuple_witness with "Hclient").
    iApply (wp_forward_scalar i64 make new (i2v 1 i64) 1 _ eq_refl with "Hmake").
    iPoseProof (wp_obtain_reserved env c r t interp error_class mt cache alloc build new
      (i2v 1 i64) (ptr x) (ptr cls) 1 count next pool Hpop eq_refl ltac:(lia) (proj1 Hcount)
      with "Hnew Hpool Hbucket Hblock") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hrecent & Hbucket & Hblock)".
    destruct Hv as [-> Hnz]. iRight. iExists (ptr x). iSplit; first done.
    iAssert (loc_in_bounds (ptr x) 0) as "#Harg".
    { iDestruct "Hblock" as "[#Hx _]". iApply (loc_in_bounds_shorten with "Hx"). lia. }
    iFrame "Harg".
    iApply (wp_finish_witness_at original fill drop a N table w x y flags k cell gcflags pool z b count next _
      Haddr Hk Hclass Hnew Hout Hy Hflag Hgc Hrelease Hdrop Hrt Htls Hpush
      Hruntime Hbase Hn Hinc Hcount Hb Hnz with
      "Hfill Hdrop Htable Hmalloc Hfree Hheader Hflags Hbudget Hslot Hcls Hbucket Hblock
       Hw Hrecent Hctrl Hcell").
    by iIntros (v) "$".
  Qed.

  Definition witness_result := witness_result_at None.
  Definition wp_finish_witness := wp_finish_witness_at None.
  Definition wp_client_tuple_witness := wp_client_tuple_witness_at None.
End Witness.
