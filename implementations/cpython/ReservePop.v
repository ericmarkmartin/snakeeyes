From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields TruthOps Thread Increment CountWord GCNewCode GCReference
  GCInterpreter GCTrackFrame GCTrack GCLinkFields MemoryErrorCode NoMemoryGuard NoMemory
  ReserveFields ReserveCells ReserveState ReserveFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma reserve_runtime_size :
  ly_size struct_runtime = ly_size GCNewCode.struct_runtime.
Proof. apply Nat2Z.inj. vm_compute. done. Qed.

Section Reuse.
  Context `{!refinedcG Σ}.

  Definition reserve_node p next : iProp Σ :=
    (loc_in_bounds p (ly_size struct_baseexception) ∗ pointer_word (exception_dict p) next ∗
      exception_args p ↦|void*| ∗ count_space p ∗ gc_fresh p)%I.

  Definition reused_exception rt p : iProp Σ :=
    (loc_in_bounds p (ly_size struct_baseexception) ∗ pointer_word (exception_dict p) NULL_loc ∗
      pointer_word (exception_args p) (empty_tuple rt) ∗ low_count p 1 ∗ upper_half p)%I.

  Definition recycling_entries c d init : iProp Σ :=
    (fntbl_entry (reserve_initialize d) (impl__Py_NewReference init) ∗
     fntbl_entry init (impl_new_reference (reserve_runtime d)) ∗
     track_entries c (reserve_track d))%I.

  Lemma wps_reserve_callback (api a p : loc) (P : iProp Σ) s blocks Φ :
    has_layout_loc a void* -> a ↦ val_of_loc p -∗
    WP call_ptr api p {{ _, P }} -∗
    (a ↦ val_of_loc p -∗ P -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (expr: Call (Val api) [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))]; s)
      {{ blocks, Φ }}.
  Proof.
    iIntros (Ha) "Ha Hcall Hnext". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. wp_bind.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_cast_loc _ _ p); first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hcall"). iIntros (v) "HP".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    by iApply ("Hnext" with "Ha HP").
  Qed.

  Definition reuse_entries d init :=
    (fntbl_entry (reserve_initialize d) (impl__Py_NewReference init) ∗
      fntbl_entry init (impl_new_reference (reserve_runtime d)))%I.

  (* A caller may retain the predecessor as a pointer instead of just
     recording its numeric value. This matters when another object is
     unlinked from the generation before recovery returns to Python. *)
  Definition reserve_append c d t interp head p (Q : iProp Σ) :=
    (track_context c t interp head -∗ gc_fresh p -∗
      WP call_ptr (reserve_track d) p {{ _, track_context c t interp head ∗ Q }})%I.

  (* One reserve object is taken from the free list, initialized and
     appended to the generation. No fresh allocation is requested. *)
  Theorem wp_reserve_pop_with e c d t interp init head p next n Q :
    1 ≤ n -> reserve_entries e c d -∗ reuse_entries d init -∗
    reserve_thread c t interp -∗ pointer_word (reserve_head (exception_state interp)) p -∗
    signed_cell (reserve_count (exception_state interp)) n -∗ reserve_node p next -∗
    tracer_disabled (reserve_runtime d) -∗ generation_field interp head -∗
    reserve_append c d t interp head p Q -∗
    WP reserve_call e {{ r,
      ⌜r = val_of_loc p⌝ ∗ reserve_thread c t interp ∗
      pointer_word (reserve_head (exception_state interp)) next ∗
      signed_cell (reserve_count (exception_state interp)) (n - 1) ∗
      reused_exception (reserve_runtime d) p ∗ tracer_disabled (reserve_runtime d) ∗
      generation_field interp head ∗ Q }}.
  Proof.
    iIntros (Hpos) "Hentries [Hnew Hinit] Hthread Hhead Hn
      (#Hp & Hdict & Hargs & Hcount & Hfresh) Htracer Hgen Htrack".
    iAssert (loc_in_bounds p 0) as "#Hp0"; first by iApply (loc_in_bounds_shorten with "Hp"); lia.
    iDestruct (loc_in_bounds_has_alloc_id with "Hp0") as %[id Hid].
    have Hnz : p ≠ NULL_loc by intros ->; discriminate.
    iApply (wp_reserve_head with "Hentries Hthread Hhead []"); first by iApply wp_if_precond_alloc.
    iIntros (f) "Hin Hx Hi [%Hs Hs] Hthread Hhead".
    rewrite /reserve_branch decide_False; last done. reserve_jump.
    remember struct_runtime as rt. remember struct_singletons as ss.
    iAssert (loc_in_bounds interp (ly_size struct__is)) as "#Hb".
    { by iDestruct "Hthread" as "[$ _]". }
    iDestruct (reserve_bounds with "Hb") as "[#Hbstate _]".
    iPoseProof (read_local_member _ _ struct__Py_exc_state "memerrors_freelist"
      Hs ltac:(by eexists) with "Hbstate") as "#Haddr".
    iPoseProof (read_word _ _ _ p with "Haddr") as "#Hread". wps_bind.
    iApply ("Hread" with "[$Hs $Hhead]"). iIntros "[Hs Hhead]".
    iPoseProof (forget_word with "Hx") as "Hx".
    iApply (wps_store _ _ _ PtrOp with "Hx"); first apply val_of_loc_n_length.
    iIntros (Hx) "Hx". wps_bind. iApply wp_operand.
    iPoseProof (read_local_member _ _ struct_baseexception "dict" Hx ltac:(by eexists)
      with "Hp") as "#Hdictaddr".
    iPoseProof (read_word _ _ _ next with "Hdictaddr") as "#Hnext".
    iApply ("Hnext" with "[$Hx $Hdict]"). iIntros "[Hx Hdict]".
    iApply (wp_cast_loc _ _ next); first apply val_to_of_loc. iNext.
    iPoseProof (forget_word with "Hhead") as "Hhead".
    iApply (wps_word with "Haddr Hs Hhead"). iIntros "Hs Hhead".
    iApply (wps_reserve_decrement _ _ _ _ _ _ Hs Hpos with "Hbstate Hs Hn").
    iIntros "Hs Hn".
    iPoseProof (forget_word with "Hdict") as "Hdict".
    iApply (wps_word with "Hdictaddr Hx Hdict"). iIntros "Hx Hdict".
    wps_bind. iApply wp_operand. subst rt ss.
    iAssert (loc_in_bounds (reserve_runtime d) (ly_size struct_runtime)) as "#Hrt".
    { rewrite reserve_runtime_size. by iDestruct "Htracer" as "[$ _]". }
    iPoseProof (read_empty_tuple with "Hrt") as "#Htuple".
    iApply ("Htuple" with "[]"); first done. iIntros "_".
    iApply (wp_cast_loc _ _ (empty_tuple (reserve_runtime d))); first apply val_to_of_loc. iNext.
    iPoseProof (read_local_member _ _ struct_baseexception "args" Hx ltac:(by eexists)
      with "Hp") as "#Hargsaddr".
    iApply (wps_word with "Hargsaddr Hx Hargs"). iIntros "Hx Hargs".
    iPoseProof (wp__Py_NewReference with "Hnew Hinit Hcount Htracer") as "Hinitialize".
    iApply (wps_reserve_callback _ _ _ _ _ _ _ Hx with "Hx Hinitialize").
    iIntros "Hx (Hlow & Hupper & Htracer)".
    iDestruct "Hthread" as "(_ & Htls & Hfield)".
    iPoseProof ("Htrack" with "[$Htls $Hfield $Hgen] Hfresh") as "Happend".
    iApply (wps_reserve_callback _ _ _ _ _ _ _ Hx with "Hx Happend").
    iIntros "Hx [(Htls & Hfield & Hgen) Hlist]".
    reserve_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hx with "Hx"). iIntros "Hx".
    iApply (wp_not_null with "[]"); first by iApply wp_if_precond_alloc.
    rewrite bool_decide_true; last done.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done. reserve_jump.
    wps_bind. iApply wp_operand. iApply (wp_ptr_local _ _ _ Hx with "Hx"). iIntros "Hx".
    iApply (wp_cast_loc _ _ p); first apply val_to_of_loc. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Hx with "Hx") as "Hx".
    iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
    iFrame "Hin Hx Hi Hs". iSplit; first done.
    iFrame "Htracer Hgen Hlist Hn". iSplitL "Htls Hfield"; first by iFrame "Hb ∗".
    iSplitL "Hhead"; first done. rewrite /reused_exception /exception_dict /exception_args.
    by iFrame "Hp ∗".
  Qed.

  Theorem wp_reserve_pop e c d t interp init head objects p next n :
    1 ≤ n -> reserve_entries e c d -∗ recycling_entries c d init -∗
    reserve_thread c t interp -∗ pointer_word (reserve_head (exception_state interp)) p -∗
    signed_cell (reserve_count (exception_state interp)) n -∗ reserve_node p next -∗
    tracer_disabled (reserve_runtime d) -∗ generation_field interp head -∗
    gc_generation head objects -∗
    WP reserve_call e {{ r,
      ⌜r = val_of_loc p⌝ ∗ reserve_thread c t interp ∗
      pointer_word (reserve_head (exception_state interp)) next ∗
      signed_cell (reserve_count (exception_state interp)) (n - 1) ∗
      reused_exception (reserve_runtime d) p ∗ tracer_disabled (reserve_runtime d) ∗
      generation_field interp head ∗ gc_generation head (objects ++ [p]) }}.
  Proof.
    iIntros (Hpos) "Hentries (Hnew & Hinit & Htrack) Hthread Hhead Hn Hnode Htracer Hgen Hlist".
    iApply (wp_reserve_pop_with _ _ _ _ _ _ _ _ _ _ _ Hpos with
      "Hentries [$Hnew $Hinit] Hthread Hhead Hn Hnode Htracer Hgen").
    iIntros "Hctx Hfresh". by iApply (wp_track_append with "Htrack Hctx Hlist Hfresh").
  Qed.
End Reuse.
