From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Ssize.
From SnakeEyes.CPython Require Import ReserveCells ListShiftOps StackUnpackFrame StackUnpackMask
  StackUnpackSpace.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Control.
  Context `{!refinedcG Σ}.

  Lemma wps_su_choose dict e f ok Φ :
    su_checked f ok -∗
    (su_mask f ↦|it_layout u64| -∗
      WPs Goto (if ok then "#12" else "#11") {{ su_blocks dict e f, Φ }}) -∗
    WPs Goto "#9" {{ su_blocks dict e f, Φ }}.
  Proof.
    iIntros "Hmask Hnext". iDestruct "Hmask" as (v [Ha Hv]) "Ha".
    su_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_cast_int _ _ (i2v 0 u64) 0); [done|done|]. iNext.
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iPoseProof (forget_int _ _ _ _ Ha Hv with "Ha") as "Ha".
    iApply (wp_int_eq _ _ _ 0 (su_bit ok)); [done|done|]. iNext.
    destruct ok.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply ("Hnext" with "Ha").
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply ("Hnext" with "Ha").
  Qed.

  (* The sparse cursor and dense index are initialized independently.
     Compute the start of the values segment once, using nargs alone. *)
  Lemma wps_su_initialize dict e f array (n : nat) Φ :
    loc_in_bounds (su_kw_at array n) 0 -∗ pointer_word (su_stack f) array -∗
    number (su_nargs f) n -∗ su_kwstack f ↦|void*| -∗
    su_pos f ↦|it_layout i64| -∗ su_i f ↦|it_layout i64| -∗ su_mask f ↦|it_layout u64| -∗
    (pointer_word (su_stack f) array -∗ number (su_nargs f) n -∗
      pointer_word (su_kwstack f) (su_kw_at array n) -∗
      number (su_pos f) 0 -∗ number (su_i f) 0 -∗ su_checked f true -∗
      WPs Goto "#7" {{ su_blocks dict e f, Φ }}) -∗
    WPs Goto "#6" {{ su_blocks dict e f, Φ }}.
  Proof.
    iIntros "#Hb [%Ha Ha] Hn Hdst Hp Hi Hmask Hnext".
    su_jump. wps_bind.
    iApply (wp_slot_address _ _ _ _ _ Ha with "Hb Ha Hn"). iIntros "Ha Hn".
    iApply (wps_store _ _ _ PtrOp with "Hdst"); first apply val_of_loc_n_length.
    iIntros (Hdst) "Hdst".
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hp"); first done. iIntros (Hp) "Hp".
    wps_bind. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first done. iIntros (Hi) "Hi".
    wps_bind. iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 28 u64) 28); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ 1 28 (1 ≪ 28)); [done|done|done|done|].
    iIntros (r Hr). iNext. have Hresult := val_to_of_Z _ _ _ _ Hr.
    iApply (wps_store _ _ _ (IntOp u64) with "Hmask"); first exact (val_to_Z_length _ _ _ Hresult).
    iIntros (Hm) "Hmask". iApply ("Hnext" with "[$Ha] Hn [$Hdst] [Hp] [Hi] [Hmask]"); try done.
    - iExists (i2v 0 i64). by iFrame.
    - iExists (i2v 0 i64). by iFrame.
    - iExists r. by iFrame.
  Qed.
End Control.
