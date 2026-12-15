From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Objects ObjectInit.
From SnakeEyes.Iris Require Import Ownership ObjectInit.
From SnakeEyes.CAPI Require Import Unary Indexed Ternary Memory ObjectInit.
From SnakeEyes.CPython Require Import ReferenceCounts GCHeader GCType GCTrackFrame
  NoMemoryGuard ReserveState ReserveLink MemoryGC InitFrame InitApi InitReserve
  GenericCode GenericNew GenericTrack GenericWorker GenericZero GenericPlain GenericClass
  GenericGCStorage GenericGCWorker GenericGCModel GenericGCInstall.

Section Tracked.
  Context `{!refinedcG Σ, !objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt slot : loc.
  Variable collecting word : Z -> iProp Σ.
  Local Notation m := (tracked_model profile interp).
  Local Notation runtime := (tracked_runtime γ e c d t interp error_class mt collecting word).
  Local Notation borrow := (counted_receiver γ (λ p : loc, p)).
  Local Notation receiver := (tracked_class γ profile slot).
  Local Notation fresh := (InitGraph.instance_owner γ (gc_body_ticket token)).
  Local Notation result recv := (alloc_postcondition c_target m runtime recv NULL_loc fresh zero_byte).
  Local Notation waiting :=
    (waiting_for_track γ profile token e c d t interp error_class mt collecting word).

  Definition tracked_entries a malloc : iProp Σ :=
    (∃ track alloc,
      fntbl_entry slot (impl_PyType_GenericAlloc track alloc (generic_test a)) ∗
      allocation_worker_entries a alloc malloc ∗ gc_worker_entries c t interp collecting word a track ∗
      variable_entries (generic_init a) ∗ recovery_entries e c d (report_oom (generic_init a)))%I.

  Lemma restore_tracked_class track h cls q row bases l flags w n r :
    kind row = ClassBases bases -> profile cls = Some l -> gc_layout l -> plain_gc_flags flags ->
    object_fact γ cls q row -∗ alloc_field h slot -∗
    worker_result h l flags (waiting track h cls w l n) r -∗
    pending_alloc h track (result receiver h cls w l n) r.
  Proof.
    iIntros (Hkind Hl Hlayout Hflags) "Hfact Hslot H".
    iDestruct "H" as (p ->) "(Hb & Hext & Hflags & Hwaiting)".
    iAssert (collector_flags h flags -∗ result borrow h cls w l n p -∗ result receiver h cls w l n p)%I
      with "[Hfact Hslot Hext]" as "Hback".
    { iIntros "Hflags [Hborrow Hrest]". iFrame "Hrest".
      by iApply (close_allocation_class _ _ _ _ _ _ _ _ _ _ _ _ Hkind Hl Hlayout Hflags
        with "Hfact Hborrow Hslot Hext Hflags"). }
    iExists p. iSplit; first done. iEval (rewrite /waiting_for_track) in "Hwaiting".
    destruct (decide (p = NULL_loc)).
    - by iApply ("Hback" with "Hflags Hwaiting").
    - iFrame "Hb". iExists flags. iFrame "Hflags". iIntros "Hflags".
      rewrite /finish_alloc (proj1 Hflags).
      iApply (wp_wand with "Hwaiting"). iIntros (v) "Hpost".
      by iApply ("Hback" with "Hflags Hpost").
  Qed.

  (* The signed generation-zero allocation counter is incremented
     independently of the size_t computation in the worker. *)
  Theorem wp_tracked_alloc a malloc h i n cls l w :
    runtime_global (header_code (generic_init a)) = reserve_runtime d ->
    (allocations_count (collector w) + 1)%Z ∈ i32 ->
    val_to_Z i i64 = Some n -> profile cls = Some l -> generic_fits c_target l n ->
    tracked_entries a malloc -∗ malloc_api (aligned_ticket token) ObjectDomain malloc -∗
    zero_block (zero_memory a) -∗ receiver h cls -∗ runtime w None -∗
    WP call_index slot h i {{ allocation_result (result receiver h cls w l n) }}.
  Proof.
    iIntros (Hrt Hinc Hi Hl Hfit) "Hentries Hmalloc Hzero Hclass Hw".
    iDestruct "Hentries" as (track alloc) "(Hentry & #Hworker & Hgc & Hinit & Hoom)".
    iPoseProof "Hworker" as "[_ [(_ & _ & #Htest) _]]".
    iApply (wp_generic_track _ _ _ _ _ _ _ _ Hi with "Hentry Htest").
    iDestruct (open_allocation_class _ _ _ _ _ _ _ _ Hl with "Hclass")
      as (q row bases flags (Hkind & Hlayout & Hflags)) "(Hfact & Hh & Hslot & Hext & Hflags)".
    iAssert (⌜is_class (InitGraph.live_objects (instances w)) cls⌝)%I as %Hcls.
    { iDestruct "Hw" as "[[[_ H] _] _]". iDestruct "H" as (roots) "[Hstore _]".
      iDestruct (object_lookup with "Hstore Hfact") as %Hrow. iPureIntro. by exists row, bases. }
    iPoseProof (wp_gc_worker_install γ profile token e c d t interp error_class mt collecting word
      a track h i n cls l w Hrt Hinc Hi Hl Hcls Hfit with "Hgc Hinit Hoom Hh Hw") as "Hinstall".
    iPoseProof (wp_gc_untracked _ _ _ _ _ _ _ _ _ _ Hi Hflags Hfit Hlayout
      with "Hworker Hmalloc Hzero Hext Hflags Hinstall") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
    by iApply (restore_tracked_class _ _ _ _ _ _ _ _ _ _ _ Hkind Hl Hlayout Hflags
      with "Hfact Hslot Hresult").
  Qed.

  Theorem wp_tracked_new a api malloc h args kw cls l w :
    runtime_global (header_code (generic_init a)) = reserve_runtime d ->
    (allocations_count (collector w) + 1)%Z ∈ i32 ->
    profile cls = Some l -> generic_fits c_target l 0 ->
    fntbl_entry api impl_PyType_GenericNew -∗ tracked_entries a malloc -∗
    malloc_api (aligned_ticket token) ObjectDomain malloc -∗ zero_block (zero_memory a) -∗
    receiver h cls -∗ runtime w None -∗
    WP call_three api h (val_of_loc args) kw {{ allocation_result (result receiver h cls w l 0) }}.
  Proof.
    iIntros (Hrt Hinc Hl Hfit) "Hapi Hentries Hmalloc Hzero [Heq Hclass] Hw".
    iDestruct "Hclass" as (q row bases l' flags) "(Hmeta & Hfact & Hslot & Hext & Hflags)".
    iApply (wp_generic_dispatch with "Hapi Hslot"). iIntros (i Hi) "Hslot".
    iApply (wp_tracked_alloc _ _ _ _ _ _ _ _ Hrt Hinc Hi Hl Hfit with
      "Hentries Hmalloc Hzero [-Hw] Hw").
    iFrame "Heq". iExists q, row, bases, l', flags. by iFrame.
  Qed.
End Tracked.
