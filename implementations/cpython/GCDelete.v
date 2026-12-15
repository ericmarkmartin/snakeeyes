From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import GC.
From SnakeEyes.CAPI Require Import Status Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields GCType GCPreHeader GCLinks GCObserveBits GCObserve
  GCControlState GCDeleteFrame GCDeleteCount.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Ltac delete_jump :=
  iApply wps_goto; [by rewrite /delete_blocks lookup_fmap /=|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Delete.
  Context `{!refinedcG Σ}.

  Definition removal d p k (R : iProp Σ) :=
    if bit_value IsTracked k then (WP call_ptr (list_remove d) (gc_head p) {{ _, R }})%I else R.

  Lemma wps_delete_remove e d f p k r R Φ :
    val_to_Z r i32 = Some (bool_code (bit_value IsTracked k)) ->
    has_layout_loc (header_slot f) void* ->
    header_slot f ↦ val_of_loc (gc_head p) -∗ removal d p k R -∗
    (header_slot f ↦|void*| -∗ R -∗ WPs Goto "#1" {{ delete_blocks e d f, Φ }}) -∗
    WPs (if{IntOp i32, Some "#1"}: Val r then Goto "#5" else Goto "#6")
      {{ delete_blocks e d f, Φ }}.
  Proof.
    iIntros (Hr Hg) "Hg Hremove Hnext". iApply (wps_if _ _ _ _ _ _ _ _ Hr).
    rewrite /removal. destruct (bit_value IsTracked k).
    - delete_jump. wps_bind.
      iApply (wp_call_pointer _ _ _ _ Hg with "Hg"). iIntros "Hg".
      iApply (wp_wand with "Hremove"). iIntros (v) "HR".
      iApply wps_exprs. iApply step_fupd_intro => //. iNext.
      iPoseProof (forget_pointer _ _ Hg with "Hg") as "Hg". by iApply ("Hnext" with "Hg HR").
    - delete_jump. iPoseProof (forget_pointer _ _ Hg with "Hg") as "Hg".
      by iApply ("Hnext" with "Hg Hremove").
  Qed.

  (* Separate the internal calls. The public teardown contract only
     permits untracked objects. The code also removes a linked object
     before handing the block back to its allocator. *)
  Lemma wp_delete e d api t interp n p ty flags k (R Q : iProp Σ) :
    delete_entries e d api -∗ gc_context e t interp -∗ allocation_count interp n -∗
    loc_in_bounds (storage_base p flags) 0 -∗ delete_type p ty -∗ collector_flags ty flags -∗
    bit_cell IsTracked p k -∗ (bit_cell IsTracked p k -∗ removal d p k R) -∗
    (delete_type p ty -∗ R -∗ WP call_ptr (object_free d) (storage_base p flags) {{ _, Q }}) -∗
    WP call_ptr api p {{ _, gc_context e t interp ∗ allocation_count interp (after_delete n) ∗
      collector_flags ty flags ∗ Q }}.
  Proof.
    iIntros "(Hapi & Hstate & Hsize & Hfeature & Htest & #Hhead)
      Hctx Hcount #Hbase Htype Hflags Hcell Hremove Hfree".
    iAssert (loc_in_bounds (gc_head p) 16) as "#Hb"; first by iDestruct "Hcell" as "[$ _]".
    iApply (wp_delete_frame with "Hapi"). iIntros (f Ha) "Ha Hprefix Hgc Hs".
    delete_jump. wps_bind.
    iApply (wp_delete_prefix _ _ _ _ _ _ Ha with "Hsize Hfeature Ha Htype Hflags").
    iIntros (v Hv) "Ha Htype Hflags".
    iApply (wps_store _ _ _ (IntOp u64) with "Hprefix"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hprefix) "Hprefix". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp__Py_AS_GC with "Hhead Hb") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r ->).
    iApply (wps_store _ _ _ PtrOp with "Hgc"); first apply val_of_loc_n_length.
    iIntros (Hg) "Hgc". wps_bind.
    iApply (wp_observed_call _ IsTracked _ _ _ Ha with "Ha"). iIntros "Ha".
    iPoseProof (wp_gc_bit IsTracked with "Htest Hhead Hcell") as "Hbit".
    iApply (wp_wand with "Hbit"). iIntros (r) "[%Hr Hcell]".
    iApply (wps_delete_remove _ _ _ _ _ _ _ _ Hr Hg with "Hgc (Hremove Hcell)").
    iIntros "Hgc HR".
    iApply (wps_delete_count with "Hstate Hctx Hcount Hs").
    iIntros "Hs Hctx Hcount".
    delete_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_left_operand. iPoseProof (read_local _ p Ha) as "#Hread".
    iPoseProof (read_cast with "Hread") as "#Hcast".
    iApply (wp_int_local _ _ _ _ _ Hprefix Hv with "Hprefix"). iIntros "Hprefix".
    iApply wp_right_operand. iApply ("Hcast" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_neg_offset _ _ p _ _ _ _ _ (val_to_of_loc p) Hv with "Hbase").
    iNext. iApply (wp_wand with "(Hfree Htype HR)"). iIntros (u) "HQ".
    iApply wps_exprs. iApply step_fupd_intro => //. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hprefix Hv with "Hprefix") as "Hprefix". by iFrame.
  Qed.
End Delete.
