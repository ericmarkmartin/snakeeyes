From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Memory Objects ObjectInit.
From SnakeEyes.Iris Require Import Ownership ObjectInit.
From SnakeEyes.CAPI Require Import Memory ObjectInit.
From SnakeEyes.CPython Require Import ReferenceCounts GCHeader GCTrackFrame GCType
  NoMemoryGuard ReserveState ReservePool ReserveHeap MemoryGC InitFrame InitApi InitGraph InitReserve
  GenericNew GenericTrack GenericApi GenericWorker GenericSize GenericZero GenericInstall
  GenericPlain GenericClass.

Section Reserve.
  Context `{!refinedcG Σ, !objectsG Σ loc}.
  Variable γ : object_names.
  Variable profile : loc -> option instance_layout.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt slot : loc.
  Local Notation m := (instance_model profile interp).
  Local Notation runtime := (instance_runtime γ e c d t interp error_class mt).
  Local Notation borrow := (counted_receiver γ (λ p : loc, p)).
  Local Notation receiver := (ordinary_class γ profile slot).
  Local Notation fresh := (instance_owner γ token).
  Local Notation result recv := (alloc_postcondition c_target m runtime recv NULL_loc fresh zero_byte).

  Lemma ordinary_slot : ⊢ default_slot m runtime receiver slot.
  Proof.
    iIntros "!>" (h cls w l Hl) "[Heq H] Hw".
    iDestruct "H" as (q row bases l' flags) "(Hmeta & Hfact & Hslot & Hext & Hflags)".
    iSplit; first done. iFrame "Hslot". iIntros "Hslot". iFrame "Hw Heq".
    iExists q, row, bases, l', flags. by iFrame.
  Qed.

  Lemma worker_recovery a h i n cls l w :
    runtime_global (header_code (generic_init a)) = reserve_runtime d ->
    val_to_Z i i64 = Some n -> profile cls = Some l ->
    is_class (live_objects w) cls -> generic_fits c_target l n -> unprefixed l ->
    variable_entries (generic_init a) -∗ recovery_entries e c d (report_oom (generic_init a)) -∗
    borrow h cls -∗ runtime w None -∗
    worker_install (aligned_ticket token) a h i l n (result borrow h cls w l n).
  Proof.
    iIntros (Hrt Hi Hl Hcls Hfits Hplain) "Hinit Hoom Hh Hw". iSplit.
    - iDestruct "Hw" as "[Htable Hpool]".
      iPoseProof (wp_PyErr_NoMemory_reserve with "Hoom Hpool") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (r) "[-> Hpool]".
      iSplit; first done. iFrame "Hh".
      iExists (Raised (selected_error interp (error_pool w))), (with_failure w).
      iSplit; first done. rewrite /instance_runtime /with_failure /=. by iFrame.
    - iIntros (p Hnz) "Hblock".
      iApply (wp_selected_init m runtime borrow fresh token a h p i cls w l n Hi Hnz Hl Hcls Hfits Hplain
        with "Hinit [] Hh Hw Hblock"). by iApply init_graph.
  Qed.

  Lemma restore_class track h cls q row bases l flags w n r :
    kind row = ClassBases bases -> profile cls = Some l -> unprefixed l -> plain_flags flags ->
    object_fact γ cls q row -∗ alloc_field h slot -∗
    worker_result h l flags (result borrow h cls w l n) r -∗
    pending_alloc h track (result receiver h cls w l n) r.
  Proof.
    iIntros (Hkind Hl Hplain Hflags) "Hfact Hslot H".
    iDestruct "H" as (p ->) "(Hb & Hext & Hflags & Hh & Hrest)".
    iPoseProof (close_ordinary_class _ _ _ _ _ _ _ _ _ _ Hkind Hl Hplain Hflags
      with "Hfact Hh Hslot Hext") as "Hclose".
    iExists p. iSplit; first done. destruct (decide (p = NULL_loc)).
    - iFrame "Hrest". by iApply ("Hclose" with "Hflags").
    - iFrame "Hb". iExists flags. iFrame "Hflags". iIntros "Hflags".
      rewrite /finish_alloc (proj1 Hflags). iFrame "Hrest". by iApply ("Hclose" with "Hflags").
  Qed.

  Theorem wp_plain_untracked a alloc track malloc :
    runtime_global (header_code (generic_init a)) = reserve_runtime d ->
    allocation_worker_entries a alloc malloc -∗
    malloc_api (aligned_ticket token) ObjectDomain malloc -∗ zero_block (zero_memory a) -∗
    variable_entries (generic_init a) -∗ recovery_entries e c d (report_oom (generic_init a)) -∗
    untracked_api m runtime receiver fresh alloc track.
  Proof.
    iIntros (Hrt) "#Hworker #Hmalloc #Hzero #Hinit #Hoom".
    iIntros "!>" (h i cls w l n Hi [Hl Hfit]) "Htype Hw".
    change (profile cls = Some l) in Hl.
    iDestruct (open_ordinary_class _ _ _ _ _ _ Hl with "Htype")
      as (q row bases flags (Hkind & Hplain & Hflags)) "(Hfact & Hh & Hslot & Hext & Hflags)".
    iAssert (⌜is_class (live_objects w) cls⌝)%I as %Hclass.
    { iDestruct "Hw" as "[[_ H] _]". iDestruct "H" as (roots) "[Hstore _]".
      iDestruct (object_lookup with "Hstore Hfact") as %Hrow.
      iPureIntro. by exists row, bases. }
    iPoseProof (worker_recovery a h i n cls l w Hrt Hi Hl Hclass Hfit Hplain
      with "Hinit Hoom Hh Hw") as "Hinstall".
    iPoseProof (wp__PyType_AllocNoTrack _ _ _ _ _ _ _ _ _ _ Hi Hflags Hfit
      with "Hworker Hmalloc Hzero Hext Hflags Hinstall") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
    by iApply (restore_class _ _ _ _ _ _ _ _ _ _ _ Hkind Hl Hplain Hflags
      with "Hfact Hslot Hresult").
  Qed.
End Reserve.
