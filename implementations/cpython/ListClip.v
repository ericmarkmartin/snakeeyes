From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Branch IntBranch Stack Ssize.
From SnakeEyes.CPython Require Import GCMalloc ListInsertFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition lower_insert (n j : Z) := if (j <? 0)%Z then Z.max 0 (j+n) else j.
Definition clip_insert (n j : Z) := Z.min n (lower_insert n j).

Lemma clip_insert_bound n j : 0 ≤ n -> 0 ≤ clip_insert n j ≤ n.
Proof.
  intros Hn. rewrite /clip_insert /lower_insert.
  destruct (j <? 0)%Z eqn:Hj; first lia. apply Z.ltb_ge in Hj. lia.
Qed.

Lemma clip_insert_offset {A} (xs : list A) j :
  clip_insert (length xs) j = Z.of_nat (insertion_offset xs j).
Proof.
  rewrite /clip_insert /lower_insert /insertion_offset.
  destruct (j <? 0)%Z eqn:Hj.
  - apply Z.ltb_lt in Hj. rewrite Z2Nat.id; lia.
  - apply Z.ltb_ge in Hj. rewrite Z2Nat.id; lia.
Qed.

Section Clip.
  Context `{!refinedcG Σ}.

  Lemma wp_insert_negative a v j (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout i64) -> val_to_Z v i64 = Some j ->
    a ↦ v -∗ (a ↦ v -∗ Φ (i2v (bool_to_Z (bool_decide (j < 0))) i32)) -∗
    WP ((use{IntOp i64} (Val a)) <{IntOp i64, IntOp i64, i32}
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32)))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha HΦ". iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ j 0); [done|done|]. iNext. by iApply "HΦ".
  Qed.

  Lemma wps_clip_upper env e f n j Φ :
    number (ins_where f) j -∗ number (ins_n f) n -∗
    (number (ins_where f) (Z.min n j) -∗ number (ins_n f) n -∗
      WPs Goto "#4" {{ ins_blocks env e f, Φ }}) -∗
    WPs Goto "#3" {{ ins_blocks env e f, Φ }}.
  Proof.
    iIntros "Hj Hn Hnext". iDestruct "Hj" as (v [Ha Hv]) "Hj".
    iDestruct "Hn" as (u [Hb Hu]) "Hn". ins_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Hj"). iIntros "Hj".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hb Hu with "Hn"). iIntros "Hn".
    iApply (wp_int_gt _ _ _ j n); [done|done|]. iNext.
    destruct (decide (j > n)).
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      ins_jump. wps_bind. iApply (wp_int_local _ _ _ _ _ Hb Hu with "Hn"). iIntros "Hn".
      iPoseProof (forget_int _ _ _ _ Ha Hv with "Hj") as "Hj".
      iApply (wps_store _ _ _ (IntOp i64) with "Hj"); first exact (val_to_Z_length _ _ _ Hu).
      iIntros "_ Hj". rewrite Z.min_l; last lia.
      iApply ("Hnext" with "[Hj] [Hn]"); iExists u; by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      ins_jump. rewrite Z.min_r; last lia.
      iApply ("Hnext" with "[Hj] [Hn]"); [iExists v|iExists u]; by iFrame.
  Qed.

  (* A negative index is adjusted exactly once. Even at PY_SSIZE_T_MIN
     the signed addition is safe since the size is nonnegative. *)
  Lemma wps_clip_insert env e f n j Φ :
    0 ≤ n -> number (ins_where f) j -∗ number (ins_n f) n -∗
    (number (ins_where f) (clip_insert n j) -∗ number (ins_n f) n -∗
      WPs Goto "#4" {{ ins_blocks env e f, Φ }}) -∗
    WPs Goto "#2" {{ ins_blocks env e f, Φ }}.
  Proof.
    iIntros (Hn) "Hj Hn Hnext". iDestruct "Hj" as (v [Ha Hv]) "Hj".
    ins_jump. wps_bind. iApply (wp_insert_negative _ _ _ _ Ha Hv with "Hj"). iIntros "Hj".
    rewrite /clip_insert /lower_insert.
    destruct (j <? 0)%Z eqn:Hj; last first.
    { apply Z.ltb_ge in Hj. rewrite bool_decide_false; last lia.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. ins_jump.
      iApply (wps_clip_upper with "[Hj] Hn Hnext"). iExists v. by iFrame. }
    apply Z.ltb_lt in Hj. rewrite bool_decide_true; last done.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done. ins_jump.
    iDestruct "Hn" as (u [Hb Hu]) "Hn".
    wps_bind. iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Ha Hv with "Hj").
    iIntros "Hj". iApply wp_right_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hu with "Hn"). iIntros "Hn".
    iApply (wp_int_arithop _ _ _ _ j n (j+n)); [done|done|done| |].
    { destruct (val_to_Z_in_range _ _ _ Hv), (val_to_Z_in_range _ _ _ Hu).
      change (j+n ∈ ssize_t). split; lia. }
    iIntros (r Hr). iNext. have Hr' := val_to_of_Z _ _ _ _ Hr.
    iPoseProof (forget_int _ _ _ _ Ha Hv with "Hj") as "Hj".
    iApply (wps_store _ _ _ (IntOp i64) with "Hj"); first exact (val_to_Z_length _ _ _ Hr').
    iIntros "_ Hj". wps_bind.
    iApply (wp_insert_negative _ _ _ _ Ha Hr' with "Hj"). iIntros "Hj".
    destruct (decide (j+n < 0)) as [Hneg|Hpos].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      ins_jump. wps_bind. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
      iPoseProof (forget_int _ _ _ _ Ha Hr' with "Hj") as "Hj".
      iApply (wps_store _ _ _ (IntOp i64) with "Hj"); first done.
      iIntros "_ Hj". rewrite Z.max_l; last lia.
      iApply (wps_clip_upper _ _ _ n 0 with "[Hj] [Hn] Hnext");
        [iExists (i2v 0 i64)|iExists u]; by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      ins_jump. rewrite Z.max_r; last lia.
      iApply (wps_clip_upper _ _ _ n (j+n) with "[Hj] [Hn] Hnext");
        [iExists r|iExists u]; by iFrame.
  Qed.
End Clip.
