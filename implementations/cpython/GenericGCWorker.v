From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.CAPI Require Import Unary Indexed Memory ObjectInit.
From SnakeEyes.CPython Require Import ProtocolCode GCType GCPreHeader GCLinks GCAllocRaw
  MemoryGC InitFrame GenericCode GenericSize GenericWorker GenericZero GenericHeader GenericInstall
  GenericPlain GenericGCStorage GenericGCPrefix.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Worker.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R : loc -> iProp Σ).

  Definition gc_worker_install d h i l n R : iProp Σ :=
    ((WP Call (Val (report_oom (generic_init d))) [] {{ r, ⌜r = val_of_loc NULL_loc⌝ ∗ R NULL_loc }}) ∧
     (∀ p, ⌜p ≠ NULL_loc⌝ -∗ prefix_space p -∗
       WP call_ptr (generic_link d) p {{ _,
         owned_block (aligned_ticket (gc_body_ticket token)) ObjectDomain p
           (zero_array (body c_target l n)) -∗
         WP selected_init d h p i l n {{ _, R p }} }}))%I.

  Lemma wps_gc_success d f h i n l flags m data R :
    val_to_Z i i64 = Some n -> plain_gc_flags flags -> generic_fits c_target l n ->
    Z.of_nat (length data) = body c_target l n + 16 ->
    has_layout_loc (var_alloc f) void* ->
    fntbl_entry (generic_feature d) impl_PyType_HasFeature -∗ zero_block (zero_memory d) -∗
    var_alloc f ↦ val_of_loc m -∗ var_obj f ↦|void*| -∗
    worker_input f h i -∗ worker_lengths f (body c_target l n) 16 -∗
    owned_block (aligned_ticket token) ObjectDomain m data -∗
    instance_extent h l -∗ collector_flags h flags -∗ gc_worker_install d h i l n R -∗
    WPs Goto "#2" {{ worker_blocks d f, worker_post f (worker_result h l flags R) }}.
  Proof.
    iIntros (Hi Hflags Hfit Hlen Hm)
      "Hfeature Hzero Hm Ho Hinput Hlens Hblock Hextent Hflags [_ Hinstall]".
    have Hpos := proj1 (proj2 (generic_body_bounds _ _ Hfit)).
    iDestruct (open_gc_body _ _ _ _ Hlen Hpos with "Hblock") as "(Hpre & Hdata & %Hbody)".
    set p := gc_object m.
    iAssert (var_alloc f ↦ val_of_loc (gc_head p))%I with "[Hm]" as "Hm".
    { by rewrite /p gc_head_object. }
    iAssert (⌜p ≠ NULL_loc⌝)%I as %Hnz.
    { iDestruct "Hdata" as "[_ Hbytes]".
      iPoseProof (heap_mapsto_loc_in_bounds with "Hbytes") as "#Hb".
      iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Haddr _].
      change (1 ≤ p.2) in Haddr. iPureIntro. intros Heq. by rewrite Heq in Haddr. }
    iApply (wps_gc_prefix _ _ _ _ _ _ _ Hm with "Hm Ho Hinput Hlens Hpre").
    iIntros "Hpre Hready".
    iPoseProof ("Hinstall" $! p with "[//] Hpre") as "Hlink".
    iApply (wps_worker_link _ _ _ _ _ _ _ _ _ (proj1 Hflags) with
      "Hfeature Hready Hflags Hlink").
    iIntros "Hinit Hflags Hready".
    by iApply (wps_worker_body _ _ _ _ _ _ _ _ _ _ _ _ Hi (proj2 (proj2 Hflags)) Hnz Hbody
      with "Hzero Hready Hdata Hextent Hflags Hinit").
  Qed.

  Theorem wp_gc_untracked d api malloc h i n l flags R :
    val_to_Z i i64 = Some n -> plain_gc_flags flags -> generic_fits c_target l n -> gc_layout l ->
    allocation_worker_entries d api malloc -∗
    malloc_api (aligned_ticket token) ObjectDomain malloc -∗ zero_block (zero_memory d) -∗
    instance_extent h l -∗ collector_flags h flags -∗ gc_worker_install d h i l n R -∗
    WP call_index api h i {{ worker_result h l flags R }}.
  Proof.
    iIntros (Hi Hflags Hfit Hlayout) "Hentry Hmalloc Hzero Hextent Hflags Hinstall".
    iApply (wp_worker_request _ _ _ _ _ _ _ _ _ _ _ Hi Hfit
      (proj2 (proj2 Hflags)) (plain_preheader _ Hflags) (gc_total _ _ Hfit Hlayout)
      with "Hentry Hmalloc Hextent Hflags").
    iIntros (f) "Hfeature Hextent Hflags". iSplit.
    - iDestruct "Hinstall" as "[Hfail _]".
      iApply (wp_wand with "Hfail"). iIntros (r) "[-> HR]".
      iExists NULL_loc. rewrite decide_True; last done. by iFrame.
    - iIntros (p data [_ Hlen] Hp) "Hp Ho Hinput Hlens Hblock".
      by iApply (wps_gc_success _ _ _ _ _ _ _ _ _ _ Hi Hflags Hfit Hlen Hp
        with "Hfeature Hzero Hp Ho Hinput Hlens Hblock Hextent Hflags Hinstall").
  Qed.
End Worker.
