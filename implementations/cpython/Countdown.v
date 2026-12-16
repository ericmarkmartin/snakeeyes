From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.

Section Countdown.
  Context `{!refinedcG Σ}.

  (* Common descending loop test for long digits and tuple slots. The
     counter starts nonnegative and the final subtraction produces -1. *)
  Lemma wps_index_predecrement iloc iv i s Q (Φ : val -> iProp Σ) :
    has_layout_loc iloc (it_layout i64) -> val_to_Z iv i64 = Some i -> 0 <= i ->
    iloc ↦ iv -∗
    (∀ jv, ⌜val_to_Z jv i64 = Some (i - 1)%Z⌝ -∗ iloc ↦ jv -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val iloc <-{IntOp i64}
      (use{IntOp i64} (Val iloc)) -{IntOp i64, IntOp i64}
        (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)); s) {{ Q, Φ }}.
  Proof.
    iIntros (Hi Hiv Hlo) "Hi Hnext".
    have Hrange := val_to_Z_in_range _ _ _ Hiv.
    have Hsub : (i - 1)%Z ∈ i64.
    { change (-(2^63) <= i - 1 <= 2^63 - 1). change (-(2^63) <= i <= 2^63 - 1) in Hrange. lia. }
    wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hi Hiv with "Hi"). iIntros "Hi". wp_bind.
    iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ i 1 (i - 1)); [done|done|done|done|].
    iIntros (jv Hjv). iNext.
    have Hj := val_to_of_Z _ _ _ _ Hjv.
    iPoseProof (forget_int _ _ _ _ Hi Hiv with "Hi") as "Hi".
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first exact (val_to_Z_length _ _ _ Hj).
    iIntros (_) "Hi". by iApply ("Hnext" with "[] Hi").
  Qed.
End Countdown.
