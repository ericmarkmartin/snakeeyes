From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import GCMalloc TruthOps ListSliceDelta ReserveCells MemCopyModel RepeatHelpersCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record memory_repeat_frame := MemoryRepeatFrame {
  mr_dest : loc; mr_total : loc; mr_src : loc; mr_copied : loc; mr_amount : loc
}.

Definition memory_repeat_blocks copy f :=
  subst_stmt [("dest", val_of_loc (mr_dest f)); ("len_dest", val_of_loc (mr_total f));
    ("len_src", val_of_loc (mr_src f)); ("copied", val_of_loc (mr_copied f));
    ("bytes_to_copy", val_of_loc (mr_amount f))] <$> f_code (impl__Py_memory_repeat copy).

Ltac memory_repeat_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Definition copy_amount_expr (c m : loc) :=
  (let remaining := ((use{IntOp i64} (Val m)) -{IntOp i64, IntOp i64}
                     (use{IntOp i64} (Val c)))%E in
   IfE (IntOp i32) ((use{IntOp i64} (Val c)) >{IntOp i64, IntOp i64, i32} remaining)%E
     remaining (use{IntOp i64} (Val c))%E).

Section Step.
  Context `{!refinedcG Σ}.

  Lemma wp_copy_amount c m count total (Φ : val -> iProp Σ) :
    0 < count < total ->
    number c count -∗ number m total -∗
    (∀ r, ⌜val_to_Z r i64 = Some (Z.min count (total-count))⌝ -∗
      number c count -∗ number m total -∗ Φ r) -∗
    WP copy_amount_expr c m {{ Φ }}.
  Proof.
    iIntros (Hcount) "Hc Hm Hnext".
    iDestruct "Hc" as (cv [Hc Hcv]) "Hc". iDestruct "Hm" as (mv [Hm Hmv]) "Hm".
    have Hdiff : total-count ∈ i64.
    { have Hfit := val_to_Z_in_range _ _ _ Hmv. change (-2^63 ≤ total ≤ 2^63-1) in Hfit.
      change (-2^63 ≤ total-count ≤ 2^63-1). lia. }
    rewrite /copy_amount_expr.
    set test := ((use{IntOp i64} (Val c)) >{IntOp i64, IntOp i64, i32}
      ((use{IntOp i64} (Val m)) -{IntOp i64, IntOp i64} (use{IntOp i64} (Val c))))%E.
    wp_bind. subst test.
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hc Hcv with "Hc"). iIntros "Hc".
    iApply wp_right_operand.
    iApply (wp_slice_difference _ _ _ _ _ _ _ _ Hm Hc Hmv Hcv eq_refl Hdiff with "Hm Hc").
    iIntros (v Hv) "Hm Hc". iApply (wp_int_gt _ _ _ count (total-count)); [done|done|]. iNext.
    destruct (decide (count > total-count)).
    - rewrite bool_decide_true; last done. iApply (wp_if_int _ _ _ _ _ 1); first done.
      iApply (wp_slice_difference _ _ _ _ _ _ _ _ Hm Hc Hmv Hcv eq_refl Hdiff with "Hm Hc").
      iIntros (r Hr) "Hm Hc". rewrite Z.min_r; last lia.
      iApply ("Hnext" with "[] [Hc] [Hm]"); [done|iExists cv|iExists mv]; by iFrame.
    - rewrite bool_decide_false; last done. iApply (wp_if_int _ _ _ _ _ 0); first done.
      iApply (wp_int_local _ _ _ _ _ Hc Hcv with "Hc"). iIntros "Hc". rewrite Z.min_l; last lia.
      iApply ("Hnext" with "[] [Hc] [Hm]"); [done|iExists cv|iExists mv]; by iFrame.
  Qed.

  (* The read span is a prefix of the initialized segment. Inside the
     loop the next write starts at its end, including the
     doubling step. A final short step reads only the needed prefix. *)
  Lemma wps_copy_chunk copy f base count total (prefix bytes old : val) Φ :
    0 < count < total -> total ≤ max_int i64 ->
    Z.of_nat (length bytes) = Z.min count (total-count) ->
    length old = length bytes -> (∃ rest, prefix = (bytes ++ rest)%list) ->
    fntbl_entry copy memcpy_body -∗ pointer_word (mr_dest f) base -∗
    number (mr_total f) total -∗ number (mr_copied f) count -∗
    mr_amount f ↦|it_layout i64| -∗ base ↦ prefix -∗ (base +ₗ count) ↦ old -∗
    (pointer_word (mr_dest f) base -∗ number (mr_total f) total -∗
      number (mr_copied f) (count + Z.of_nat (length bytes)) -∗
      mr_amount f ↦|it_layout i64| -∗ base ↦ prefix -∗ (base +ₗ count) ↦ bytes -∗
      WPs Goto "#1" {{ memory_repeat_blocks copy f, Φ }}) -∗
    WPs Goto "#2" {{ memory_repeat_blocks copy f, Φ }}.
  Proof.
    iIntros (Hc Hmax Hamount Hlen [rest ->]) "Hcopy [%Ha Ha] Hm Hc Hk Hprefix Hdst Hnext".
    iEval (rewrite heap_mapsto_app) in "Hprefix". iDestruct "Hprefix" as "[Hsrc Hrest]".
    memory_repeat_jump. wps_bind. iApply (wp_copy_amount _ _ count total _ Hc with "Hc Hm").
    iIntros (v Hv) "Hc Hm". rewrite -Hamount in Hv.
    iApply (wps_store _ _ _ (IntOp i64) with "Hk"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hk) "Hk". iDestruct "Hc" as (cv [Hcl Hcv]) "Hc".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hdst") as "#B".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hcl Hcv with "Hc"). iIntros "Hc".
    iApply wp_right_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ base _ _ count); [apply val_to_of_loc|done| |].
    { rewrite offset_loc_sz1; [done|done]. }
    iNext. rewrite offset_loc_sz1; last done.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_operand. iApply (wp_int_local _ _ _ _ _ Hk Hv with "Hk"). iIntros "Hk".
    iApply (wp_integer_cast _ _ _ _ _ Hv).
    { change (0 ≤ Z.of_nat (length bytes) ≤ 2^64-1). change (total ≤ 2^63-1) in Hmax. lia. }
    iIntros (u Hu).
    iPoseProof (wp_memcpy_bytes copy _ _ _ _ _ _ Hlen Hu
      with "Hcopy Hdst Hsrc") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "(_ & Hdst & Hsrc)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hcl Hcv with "Hc"). iIntros "Hc".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hk Hv with "Hk"). iIntros "Hk".
    set k := Z.of_nat (length bytes).
    iApply (wp_int_arithop _ _ _ _ count k (count+k)); [done|done|done| |].
    { change (-2^63 ≤ count+k ≤ 2^63-1). change (total ≤ 2^63-1) in Hmax. unfold k. lia. }
    iIntros (w Hw). iNext. have Hw' := val_to_of_Z _ _ _ _ Hw.
    iPoseProof (forget_int _ _ _ _ Hcl Hcv with "Hc") as "Hc".
    iPoseProof (forget_int _ _ _ _ Hk Hv with "Hk") as "Hk".
    iApply (wps_store _ _ _ (IntOp i64) with "Hc"); first exact (val_to_Z_length _ _ _ Hw').
    iIntros (Hc') "Hc".
    iApply ("Hnext" with "[$Ha] Hm [Hc] Hk [Hsrc Hrest] Hdst"); first done.
    - iExists w. by iFrame.
    - rewrite heap_mapsto_app. by iFrame.
  Qed.
End Step.
