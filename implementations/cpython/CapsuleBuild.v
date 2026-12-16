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
  NoMemoryGuard ReserveState ReserveHeap ReserveLink TransientGC.
From SnakeEyes.Examples.Construction Require Import Code Proof.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Build.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident (λ _ _, emp%I)).
  Local Notation installed := (installed_row γ η ptr effects).
  Local Notation stage := (OccupiedTuple.complete effects).
  Implicit Types (w mid : sequence_world Id) (x old y k : Id) (xs ys : list Id) (flags : Z).
  Variable o : tuple_observer.
  Local Notation building := (private_tuple γ ptr outside effects).
  Local Notation cls := (family_class effects TuplePayload).

  Local Notation d := (obs_drop o).
  Local Notation service := (cap_service d).
  Local Notation ty := (cap_base service).
  Local Notation observer := (fn_loc (obs_callback o)).
  Variable s : observer_setup.
  Variable g : gc_new_env.
  Variable collecting word : Z -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable r : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation heap := (reserve_heap env c r t interp error_class mt).
  Local Notation recovery := (recovered env c r t interp error_class mt).
  Local Notation controls := (allocation_controls interp collecting word).

  (* While the allocator uses the thread and the exception field, keep
     the object graph and counts separate. All of these resources can
     be reassembled into the ordinary sequence runtime on either exit. *)
  Lemma separate_reserve w err :
    list_runtime token γ η ptr outside resident heap w err ⊣⊢
      runtime w None ∗ ∃ pool, heap pool err.
  Proof.
    iSplit.
    - iDestruct 1 as (roots pool Hlive) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
      iSplitR "Hreserve".
      + iExists roots, pool. by iFrame.
      + by iExists pool.
    - iIntros "[Hw Hreserve]".
      iDestruct "Hw" as (roots ignored Hlive) "(Hseq & Hcounts & Hupper & Hrows & _)".
      iDestruct "Hreserve" as (pool) "Hreserve". iExists roots, pool. by iFrame.
  Qed.

  Definition observer_header gcflags : iProp Σ :=
    (gc_type_data g ty gcflags 64 ∗ destructor_slot ty (cap_slot d) ∗ alloc_alive_loc ty)%I.

  Definition observer_body make drop :=
    impl_client_observed_fill make (setup_context s) (setup_destructor s)
      drop (setup_retain s) (setup_fill s) observer.

  Definition setup_result_at original (F : iProp Σ) w x y flags k cell gcflags pool z v : iProp Σ :=
    (observer_header gcflags ∗
      ((⌜v = i2v (-1) i32⌝ ∗ type_flags (ptr cls) flags ∗ building x [None] ∗ output_bytes void* original cell ∗
         runtime w None ∗ F ∗ controls z) ∨
       (∃ old, let allocated := add_leaf old k w in
         let after := remove_leaf old (stage allocated x [y]) in
         ⌜v = i2v 0 i32 ∧ sequence_heap w !! old = None ∧ old ≠ x ∧ old ≠ y ∧
            observed_replacement effects allocated x old y after⌝ ∗
         installed x [y] flags ∗ observed ptr cell y ∗ retired γ old ∗ runtime after None ∗
         heap pool None ∗ controls (after_transient z))))%I.

  Definition setup_result_with := setup_result_at None.

  Definition setup_result w x y flags k cell gcflags pool z :=
    setup_result_with (recovery pool) w x y flags k cell gcflags pool z.

  (* The only error branch here is allocation failure. A new capsule
     passes validation, and both stores are in bounds on a unique tuple. *)
  Theorem wp_setup_from_new_at original (F : iProp Σ) client make drop w x y flags k cell gcflags pool z :
    address_supply ptr outside w -> ty = ptr k ->
    is_class (sequence_heap w) k -> new_tuple_at effects w x -> live (sequence_heap w) y ->
    feature flags (1 ≪ 26) = true -> plain_gc_flags gcflags ->
    permits_retirement outside effects w x y k ->
    cap_runtime d = runtime_global (initialize_env g) ->
    gc_tls (cap_control d) = thread_tls c -> 0 ≤ allocations_count z ->
    fntbl_entry client (observer_body make drop) -∗ setup_entries token o s -∗
    type_flags (ptr cls) flags -∗ building x [None] -∗ runtime w None -∗ output_bytes void* original cell -∗
    destructor_slot ty (cap_slot d) -∗ alloc_alive_loc ty -∗
    WP call_three make (ptr x) (val_of_loc NULL_loc) NULL_loc
      {{ capsule_result token service g gcflags (ptr x) NULL_loc NULL_loc
        (λ _, heap pool None ∗ controls (after_link z))%I (F ∗ controls z)%I }} -∗
    WP call_three client (ptr x) (val_of_loc (ptr y)) cell
      {{ setup_result_at original F w x y flags k cell gcflags pool z }}.
  Proof.
    iIntros (Haddr Hk Hcls Hnew Hy Hflag Hgc Hrelease Hrt Htls Hn)
      "Hfn Hcode Hflags Hb Hw Hcell Hslot Halive Hmake".
    set (post := setup_result_at original F w x y flags k cell gcflags pool z).
    iApply (wp_observed_fill _ _ _ _ _ _ _ _ _ _ _
      (λ p, observe_install (setup_context s) (setup_destructor s) (setup_retain s)
          (setup_fill s) observer (ptr x) (ptr y) cell p post) post with "Hfn [-] []").
    2: by iIntros (p) "$".
    iApply (wp_wand with "Hmake"). iIntros (v) "[Htype [[-> [Hrecover Hctrl]]|Hok]]".
    - iLeft. iSplit; first done. rewrite /post /setup_result_at.
      iSplitL "Htype Hslot Halive"; first by iFrame.
      iLeft. by iFrame.
    - iDestruct "Hok" as (p [-> Hnz]) "(Hfields & Hobj & Hpool & Hctrl)".
      iRight. iExists p. iSplit; first done.
      iAssert (loc_in_bounds p 0) as "#Hp".
      { iDestruct "Hobj" as "[[#Hbound _] _]".
        iApply (loc_in_bounds_shorten with "Hbound"). lia. }
      iFrame "Hp".
      iDestruct (transient_context collecting word _ _ _ _ _ _ _ _ _ _ Htls Hn
        with "Hpool Hctrl") as "(Hctx & Hcount & Hrestore)".
      iDestruct "Htype" as "(Hcollector & Hsize & Hsat & Htrace)".
      iPoseProof (output_bytes_storage with "Hcell") as "Hcell".
      iApply (wp_register_observer token γ η ptr outside resident (λ _ _, emp%I) effects o
        s w x y flags k cell t interp gcflags (allocations_count z + 1) p post
        Haddr Hnz Hk Hcls Hnew Hy Hflag Hgc Hrelease with
        "Hcode Hflags Hb Hw Halive Hsat [Hslot Htrace Hctx Hcollector Hcount] Hfields Hobj Hcell").
      { rewrite /capsule_context Hrt. by iFrame. }
      iIntros (v) "Hdone".
      iDestruct "Hdone" as (old) "(%Hstep & Hrow & Hw & Hseen & Hret & Hsat & Hctx & _ & Halive)".
      iDestruct "Hctx" as "(Htrace & Hslot & Hctx & Hcollector & Hcount)".
      iDestruct ("Hrestore" with "Hctx Hcount") as "[Hpool Hctrl]".
      rewrite /post /setup_result_at.
      iSplitL "Hcollector Hsize Hsat Htrace Hslot Halive".
      { rewrite /observer_header /gc_type_data -Hrt. iEval (rewrite -Hk) in "Hsat".
        iEval (rewrite -Hk) in "Halive".
        by iFrame. }
      iRight. iExists old. by iFrame.
  Qed.

  Definition wp_setup_from_new_with := wp_setup_from_new_at None.

  Theorem wp_setup_from_new client make drop w x y flags k cell gcflags pool z :
    address_supply ptr outside w -> ty = ptr k ->
    is_class (sequence_heap w) k -> new_tuple_at effects w x -> live (sequence_heap w) y ->
    feature flags (1 ≪ 26) = true -> plain_gc_flags gcflags ->
    permits_retirement outside effects w x y k ->
    cap_runtime d = runtime_global (initialize_env g) ->
    gc_tls (cap_control d) = thread_tls c -> 0 ≤ allocations_count z ->
    fntbl_entry client (observer_body make drop) -∗ setup_entries token o s -∗
    type_flags (ptr cls) flags -∗ building x [None] -∗ runtime w None -∗ cell ↦|void*| -∗
    destructor_slot ty (cap_slot d) -∗ alloc_alive_loc ty -∗
    WP call_three make (ptr x) (val_of_loc NULL_loc) NULL_loc
      {{ capsule_result token service g gcflags (ptr x) NULL_loc NULL_loc
        (λ _, heap pool None ∗ controls (after_link z))%I (recovery pool ∗ controls z)%I }} -∗
    WP call_three client (ptr x) (val_of_loc (ptr y)) cell
      {{ setup_result w x y flags k cell gcflags pool z }}.
  Proof. exact (wp_setup_from_new_with (recovery pool) client make drop w x y flags k cell gcflags pool z). Qed.
End Build.
