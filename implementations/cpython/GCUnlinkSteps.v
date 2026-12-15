From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch.
From SnakeEyes.CPython Require Import GCLinks GCSetLinks GCTrackFrame GCTrack
  GCUnlinkCode GCPlainLinks.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record unlink_env := UnlinkEnv {
  get_next : loc;
  get_prev : loc;
  put_next : loc;
  put_prev : loc
}.

Definition remove_body e :=
  impl_gc_list_remove (get_next e) (get_prev e) (put_next e) (put_prev e).

Definition untrack_body e as_gc :=
  impl__PyObject_GC_UNTRACK (get_next e) (get_prev e) (put_next e) (put_prev e) as_gc.

(* The two internal routines share the entire chain of helper calls.
   UnTrack additionally clears all but the finalization bit. *)
Definition detach_steps e (g left right : loc) (finish : stmt) :=
  (left <-{PtrOp} Call (Val (get_prev e)) [@{expr} use{PtrOp} (Val g)];
   right <-{PtrOp} Call (Val (get_next e)) [@{expr} use{PtrOp} (Val g)];
   expr: (Call (Val (put_next e)) [@{expr} use{PtrOp} (Val left); use{PtrOp} (Val right)]);
   expr: (Call (Val (put_prev e)) [@{expr} use{PtrOp} (Val right); use{PtrOp} (Val left)]);
   (!{PtrOp} g) at{struct_gc_head} "_gc_next" <-{IntOp u64}
     UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 0 i32);
   finish)%E.

Definition untrack_finish (g : loc) :=
  ((!{PtrOp} g) at{struct_gc_head} "_gc_prev" <-{IntOp u64}
     (use{IntOp u64} ((!{PtrOp} g) at{struct_gc_head} "_gc_prev")) &{IntOp u64, IntOp u64}
      (UnOp (CastOp (IntOp u64)) (IntOp i32) (i2v 1 i32));
   Return VOID)%E.

Section Unlink.
  Context `{!refinedcG Σ}.

  Definition unlink_entries e :=
    (fntbl_entry (get_next e) impl__PyGCHead_NEXT ∗
      fntbl_entry (get_prev e) impl_snakeeyes_gc_plain_prev ∗
      fntbl_entry (put_next e) impl__PyGCHead_SET_NEXT ∗
      fntbl_entry (put_prev e) impl_snakeeyes_gc_plain_set_prev)%I.

  Definition removed p pred :=
    (link_cell (gc_head p) NextLink (Numeric 0) ∗
     link_cell (gc_head p) PreviousLink (Pointer pred))%I.

  Lemma link_plain h word :
    link_cell h NextLink word -∗ ⌜plain_word (Pointer h)⌝.
  Proof.
    iIntros "(_ & %Hal & _)". iPureIntro. by apply plain_next_address.
  Qed.

  Lemma wps_detach e p succ pred g l r finish blocks Φ :
    has_layout_loc g void* ->
    unlink_entries e -∗ insertion Pointer succ pred p -∗
    g ↦ val_of_loc (gc_head p) -∗ l ↦|void*| -∗ r ↦|void*| -∗
    (g ↦ val_of_loc (gc_head p) -∗ l ↦|void*| -∗ r ↦|void*| -∗
      gc_tail succ pred -∗ removed p pred -∗ WPs finish {{ blocks, Φ }}) -∗
    WPs detach_steps e g l r finish {{ blocks, Φ }}.
  Proof.
    iIntros (Hg) "(Hnext & Hprev & Hsetnext & Hsetprev)
      ([Hsucc Hforw] & Hpred & Hback) Hg Hl Hr Hpost".
    iDestruct (link_plain with "Hpred") as %Hleft.
    iDestruct (link_plain with "Hforw") as %Hnode.
    rewrite /detach_steps. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Hg with "Hg"). iIntros "Hg".
    iPoseProof (wp_plain_get PreviousLink _ _ pred _ ltac:(done)
      with "Hprev [] Hback Hpred") as "Hcall"; first iApply valid_link.
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & Hback & Hpred)".
    destruct Hv as [-> _]. iApply (wps_store _ _ _ PtrOp with "Hl"); first apply val_of_loc_n_length.
    iIntros (Hl) "Hl". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Hg with "Hg"). iIntros "Hg".
    iPoseProof (wp_plain_get NextLink _ _ succ _ ltac:(discriminate)
      with "Hnext [] Hforw Hsucc") as "Hcall"; first iApply valid_link.
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & Hforw & Hsucc)".
    destruct Hv as [-> _]. iApply (wps_store _ _ _ PtrOp with "Hr"); first apply val_of_loc_n_length.
    iIntros (Hr) "Hr".
    iPoseProof (wp__PyGCHead_SET_NEXT with "Hsetnext [] Hpred Hsucc") as "Hcall";
      first iApply valid_link.
    iApply (wps_call_link _ _ _ _ _ _ _ _ _ Hl Hr with "Hl Hr Hcall").
    iIntros "Hl Hr [Hpred Hsucc]".
    iPoseProof (wp_plain_set _ _ _ _ _ Hnode with "Hsetprev [] Hsucc Hpred") as "Hcall";
      first iApply valid_link.
    iApply (wps_call_link _ _ _ _ _ _ _ _ _ Hr Hl with "Hr Hl Hcall").
    iIntros "Hr Hl (_ & Hsucc & Hpred)".
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
    iApply (wps_write_link _ _ _ _ NextLink _ (Numeric 0) (i2v 0 u64) _ Hg ltac:(done) with "Hg Hforw").
    iIntros "Hg Hforw".
    iPoseProof (forget_pointer _ _ Hl with "Hl") as "Hl".
    iPoseProof (forget_pointer _ _ Hr with "Hr") as "Hr".
    by iApply ("Hpost" with "Hg Hl Hr [$Hsucc $Hpred] [$Hforw $Hback]").
  Qed.

  Lemma wps_untrack_finish p succ pred g blocks Φ :
    has_layout_loc g void* ->
    g ↦ val_of_loc (gc_head p) -∗ gc_tail succ pred -∗ removed p pred -∗
    (g ↦|void*| -∗ gc_tail succ pred -∗ gc_fresh p -∗ Φ VOID) -∗
    WPs untrack_finish g {{ blocks, Φ }}.
  Proof.
    iIntros (Hg) "Hg [Hsucc Hpred] [Hforw Hback] Hpost".
    iDestruct (link_plain with "Hpred") as %Hplain.
    have Hlow : Z.land pred.2 1 = 0.
    { change (Z.land pred.2 3 = 0) in Hplain.
      have H := f_equal (λ n, Z.land n 1) Hplain.
      rewrite /= -Z.land_assoc in H. exact H. }
    rewrite /untrack_finish. wps_bind. iApply wp_left_operand.
    iApply (wp_read_link _ _ PreviousLink _ _ Hg with "Hg Hback").
    iIntros (v [Hv _]) "Hg Hback".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 u64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ pred.2 1 (Z.land pred.2 1)); [done|done|done|done|].
    iIntros (r Hr). iNext. rewrite Hlow in Hr.
    have Hlink : link_value (Numeric 0) r.
    { split; first exact (val_to_of_Z _ _ _ _ Hr). done. }
    iApply (wps_write_link _ _ _ _ PreviousLink _ _ _ _ Hg Hlink with "Hg Hback").
    iIntros "Hg Hback". iApply wps_return.
    iPoseProof (forget_pointer _ _ Hg with "Hg") as "Hg".
    by iApply ("Hpost" with "Hg [$Hsucc $Hpred] [$Hforw $Hback]").
  Qed.
End Unlink.
