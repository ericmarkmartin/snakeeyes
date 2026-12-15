From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.CAPI Require Import Indexed Memory ObjectInit.
From SnakeEyes.CPython Require Import ProtocolCode SequenceCheck GCType GCPreHeader InitFrame
  GenericCode GenericSize GenericWorker GenericDimensions GenericMalloc GenericPrefix
  GenericZero GenericHeader GenericInstall.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Worker.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R : loc -> iProp Σ).

  Definition allocation_worker_entries d api malloc : iProp Σ :=
    (fntbl_entry api (worker_body d) ∗ dimension_entries d ∗
     fntbl_entry (generic_malloc d) (impl__PyObject_MallocWithType malloc) ∗
     fntbl_entry (generic_feature d) impl_PyType_HasFeature)%I.

  Definition worker_install d h i l n R : iProp Σ :=
    ((WP Call (Val (report_oom (generic_init d))) [] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗ R NULL_loc }}) ∧
     (∀ p, ⌜p ≠ NULL_loc⌝ -∗
       owned_block token ObjectDomain p (zero_array (body c_target l n)) -∗
       WP selected_init d h p i l n {{ _, R p }}))%I.

  Definition worker_result h l flags R (r : val) : iProp Σ :=
    (∃ p, ⌜r = val_of_loc p⌝ ∗ (if decide (p = NULL_loc) then emp else loc_in_bounds p 0) ∗
      instance_extent h l ∗ collector_flags h flags ∗ R p)%I.

  (* Both paths use the same zeroing call, item-size branch and
     final inline-values test after any preheader work. *)
  Lemma wps_worker_body d f h i n l flags prefix p data R :
    val_to_Z i i64 = Some n -> feature flags 4 = false -> p ≠ NULL_loc ->
    Z.of_nat (length data) = body c_target l n ->
    zero_block (zero_memory d) -∗ worker_ready f h i (body c_target l n) prefix p -∗
    owned_block token ObjectDomain p data -∗ instance_extent h l -∗ collector_flags h flags -∗
    (owned_block token ObjectDomain p (zero_array (body c_target l n)) -∗
      WP selected_init d h p i l n {{ _, R p }}) -∗
    WPs Goto "#4" {{ worker_blocks d f, worker_post f (worker_result h l flags R) }}.
  Proof.
    iIntros (Hi Hinline Hnz Hlen) "Hzero Hready [Hticket Hdata] Hextent Hflags Hinstall".
    iAssert (loc_in_bounds p 0) as "#Hbound".
    { iPoseProof (heap_mapsto_loc_in_bounds with "Hdata") as "#Hb".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iApply (wps_worker_zero _ _ _ _ _ _ _ _ _ _ Hlen with "Hzero Hready Hextent Hdata").
    iIntros "Hready Hextent Hdata".
    iPoseProof ("Hinstall" with "[$Hdata Hticket]") as "Hinit".
    { by rewrite /zero_array length_replicate -Hlen Nat2Z.id. }
    iApply (wps_worker_header _ _ _ _ _ _ _ _ _ _ _ Hi with "Hready Hinit").
    iIntros "Hready HR".
    iApply (wps_worker_return _ _ _ _ _ _ _ _ _ _ Hi Hinline with "Hready Hflags").
    iIntros "Hflags". iExists p. rewrite decide_False; last done. by iFrame "Hbound ∗".
  Qed.

  Lemma wp_worker_request d api malloc h i n l flags prefix Φ :
    val_to_Z i i64 = Some n -> generic_fits c_target l n -> feature flags 4 = false ->
    preheader_size flags = prefix -> (body c_target l n + prefix) ∈ u64 ->
    allocation_worker_entries d api malloc -∗ malloc_api token ObjectDomain malloc -∗
    instance_extent h l -∗ collector_flags h flags -∗
    (∀ f, fntbl_entry (generic_feature d) impl_PyType_HasFeature -∗
      instance_extent h l -∗ collector_flags h flags -∗
      worker_cases token d f h i (body c_target l n) prefix Φ) -∗
    WP call_index api h i {{ Φ }}.
  Proof.
    iIntros (Hi Hfit Hinline Hprefix Hsum)
      "(Hfn & Hdim & Htype & Hfeature) Hmalloc Hextent Hflags Hcases".
    iApply (wp_worker_frame _ _ _ _ _ _ Hi with "Hfn").
    iIntros (f) "Hinput Hs Hk Hp Ho".
    iApply (wps_worker_dimensions _ _ _ _ _ _ _ _ Hi Hfit Hinline
      with "Hdim Hextent Hflags Hinput Hs Hk").
    iIntros "Hextent Hflags Hinput Hlens". iEval (rewrite Hprefix) in "Hlens".
    iApply (wps_worker_malloc _ _ _ _ _ _ _ _ _ _ Hi Hsum
      with "Htype Hmalloc Hinput Hlens Hp Ho").
    by iApply ("Hcases" with "Hfeature Hextent Hflags").
  Qed.

  Lemma wps_plain_success d f h i n l flags p data R :
    val_to_Z i i64 = Some n -> plain_flags flags -> generic_fits c_target l n ->
    p ≠ NULL_loc -> Z.of_nat (length data) = body c_target l n ->
    has_layout_loc (var_alloc f) void* ->
    fntbl_entry (generic_feature d) impl_PyType_HasFeature -∗ zero_block (zero_memory d) -∗
    var_alloc f ↦ val_of_loc p -∗ var_obj f ↦|void*| -∗
    worker_input f h i -∗ worker_lengths f (body c_target l n) 0 -∗
    owned_block token ObjectDomain p data -∗ instance_extent h l -∗ collector_flags h flags -∗
    worker_install d h i l n R -∗
    WPs Goto "#2" {{ worker_blocks d f, worker_post f (worker_result h l flags R) }}.
  Proof.
    iIntros (Hi Hplain Hfit Hnz Hlen Hp)
      "Hfeature Hzero Hp Ho Hinput Hlens [Hticket Hdata] Hextent Hflags [_ Hinstall]".
    iAssert (loc_in_bounds p 0) as "#Hbound".
    { iPoseProof (heap_mapsto_loc_in_bounds with "Hdata") as "#Hb".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iApply (wps_plain_prefix _ _ _ _ _ _ _ _ Hplain Hp with
      "Hfeature Hbound Hflags Hp Ho Hinput Hlens").
    iIntros "Hflags Hready".
    iApply (wps_worker_body _ _ _ _ _ _ _ _ _ _ _ Hi (proj2 (proj2 Hplain)) Hnz Hlen
      with "Hzero Hready [$Hticket $Hdata] Hextent Hflags").
    by iApply ("Hinstall" with "[]").
  Qed.

  (* Exercise the whole stock worker for plain classes. The worker
     computes both dimensions before deciding whether to report
     failure, initialize a fixed header or initialize a variable one. *)
  Theorem wp__PyType_AllocNoTrack d api malloc h i n l flags R :
    val_to_Z i i64 = Some n -> plain_flags flags -> generic_fits c_target l n ->
    allocation_worker_entries d api malloc -∗
    malloc_api token ObjectDomain malloc -∗ zero_block (zero_memory d) -∗
    instance_extent h l -∗ collector_flags h flags -∗ worker_install d h i l n R -∗
    WP call_index api h i {{ worker_result h l flags R }}.
  Proof.
    iIntros (Hi Hplain Hfit) "Hentry Hmalloc Hzero Hextent Hflags Hinstall".
    have Hsum : (body c_target l n + 0) ∈ u64.
    { pose proof (proj2 (generic_body_bounds _ _ Hfit)) as Hb.
      change (0 ≤ body c_target l n ≤ 2^63 - 1) in Hb.
      change (0 ≤ body c_target l n + 0 ≤ 2^64 - 1). lia. }
    iApply (wp_worker_request _ _ _ _ _ _ _ _ _ _ Hi Hfit
      (proj2 (proj2 Hplain)) (plain_prefix _ Hplain) Hsum with "Hentry Hmalloc Hextent Hflags").
    iIntros (f) "Hfeature Hextent Hflags". iSplit.
    - iDestruct "Hinstall" as "[Hfail _]".
      iApply (wp_wand with "Hfail"). iIntros (r) "[-> HR]".
      iExists NULL_loc. rewrite decide_True; last done. by iFrame.
    - iIntros (p data [Hnz Hlen] Hp) "Hp Ho Hinput Hlens Hblock".
      rewrite Z.add_0_r in Hlen.
      by iApply (wps_plain_success _ _ _ _ _ _ _ _ _ _ Hi Hplain Hfit Hnz Hlen Hp
        with "Hfeature Hzero Hp Ho Hinput Hlens Hblock Hextent Hflags Hinstall").
  Qed.
End Worker.
