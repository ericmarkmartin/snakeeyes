From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Stack Unary Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell SequenceCheck
  Payload BytesViewGuard BytesReallocFrame BytesReallocGuard BytesReallocChecked.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition br_measure_target old n := if bool_decide (old = n :> Z) then "#25" else "#26".

Section Measure.
  Context `{!refinedcG Σ}.
  Implicit Types (P S : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_br_measure e s pv n p old S Φ :
    reads_size S (call_ptr (br_size e) p) old -∗
    br_control s pv n p -∗ S -∗
    (br_saved s pv n p old -∗ S -∗
      WPs Goto (br_measure_target old n) {{ br_blocks e s, br_post s Φ }}) -∗
    WPs Goto "#28" {{ br_blocks e s, br_post s Φ }}.
  Proof.
    iIntros "#Hsize ([Ha Hb] & [%Hv Hv] & Ho & Ht) HS Hnext".
    iPoseProof (read_size_call _ _ _ _ _ Hv with "Hsize") as "#Hread".
    br_jump. br_jump. wps_bind.
    iApply ("Hread" with "[$Hv $HS]"). iIntros (len Hlen) "[Hv HS]".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hlen with "Ho"). iIntros "Ho".
    wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Ho"). iIntros (o Ho) "Ho".
    iApply wp_right_operand. iApply (wp_read_integer with "Hb"). iIntros (v Hn) "Hb".
    iApply (wp_int_eq _ _ _ _ _ _ Ho Hn). iNext. iApply wps_if; first apply i2v_bool_Some.
    rewrite /br_measure_target. destruct (bool_decide (old = n));
      iApply ("Hnext" with "[Ha Hb Hv Ho Ht] HS"); rewrite /br_saved /br_args; by iFrame.
  Qed.

  Lemma wp_br_measured e api pv iv n p t flags old P S Φ :
    val_to_Z iv i64 = Some n -> bytes_flag flags = true -> 0 ≤ n ->
    br_check e api p t P -∗ reads_size S (call_ptr (br_size e) p) old -∗
    pointer_word pv p -∗ P -∗ type_flags t flags -∗ S -∗
    (∀ s, br_saved s pv n p old -∗ pointer_word pv p -∗ P -∗ type_flags t flags -∗ S -∗
      WPs Goto (br_measure_target old n) {{ br_blocks e s, br_post s Φ }}) -∗
    WP call_index api pv iv {{ Φ }}.
  Proof.
    iIntros (Hi Htype Hn) "Hcheck Hsize Hp HP Hflags HS Hnext".
    iApply (wp_br_checked _ _ _ _ _ _ _ _ _ _ Hi with "Hcheck Hp HP Hflags").
    iIntros (s) "Hctrl Hp HP Hflags".
    rewrite /br_reject Htype bool_decide_eq_false_2; last lia.
    iApply (wps_br_measure with "Hsize Hctrl HS"). iIntros "Hsaved HS".
    by iApply ("Hnext" with "Hsaved Hp HP Hflags HS").
  Qed.

  (* A successful no-op precedes all reads of the reference count, even
     if the sizes are both zero or the receiver is a bytes subclass. *)
  Lemma wp_br_same e api pv iv n p t flags P S :
    val_to_Z iv i64 = Some n -> bytes_flag flags = true -> 0 ≤ n ->
    br_check e api p t P -∗ reads_size S (call_ptr (br_size e) p) n -∗
    pointer_word pv p -∗ P -∗ type_flags t flags -∗ S -∗
    WP call_index api pv iv {{ r, ⌜r = i2v 0 i32⌝ ∗ pointer_word pv p ∗ P ∗ type_flags t flags ∗ S }}.
  Proof.
    iIntros (Hi Htype Hn) "Hcheck Hsize Hp HP Hflags HS".
    iApply (wp_br_measured _ _ _ _ _ _ _ _ _ _ _ _ Hi Htype Hn
      with "Hcheck Hsize Hp HP Hflags HS").
    iIntros (s) "Hsaved Hp HP Hflags HS".
    rewrite /br_measure_target bool_decide_eq_true_2; last done.
    br_jump. iApply wps_return. iApply (br_saved_done with "Hsaved"). by iFrame.
  Qed.
End Measure.
