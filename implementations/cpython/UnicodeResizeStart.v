From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Indexed TwoArgs Stack Branch.
From SnakeEyes.CPython Require Import Payload ReserveCells IntegerCell UCS4Widen UCS4Start
  UnicodeJoinFrame UnicodeJoinProbe UnicodeResizeGuard UnicodeResizeFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Start.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (K : loc -> iProp Σ).

  (* This read precedes even the length-zero shortcut. A zero-length
     subtype retains its identity when resized to zero. *)
  Definition ur_measure u pv n K Φ :=
    (∃ p old P, pointer_word pv p ∗ reads_size P (call_ptr (uj_length u) p) old ∗ P ∗
      (pointer_word pv p -∗ P -∗ if bool_decide (old = n) then Φ (i2v 0 i32) else K p))%I.

  Lemma wp_ur_start api e pv nv n K Φ :
    val_to_Z nv i64 = Some n ->
    fntbl_entry api (ur_worker_body e) -∗ ur_measure (ur_common e) pv n K Φ -∗
    (∀ s p, ur_saved s pv p n -∗ ur_temps s -∗ K p -∗
       WPs Goto "#1" {{ ur_blocks e s, ur_post s Φ }}) -∗
    WP call_index api pv nv {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn (%p & %old & %P & Hslot & #Hread & HP & Hpick) Hnext".
    iApply (wp_ur_frame _ _ _ _ _ _ Hv with "Hfn"). iIntros (s) "(Ha & Hb & Hp & Ho & Htemps)".
    indexed_jump. wps_bind. wp_bind.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (read_cursor with "Hslot"). iIntros "Hslot".
    iApply (wps_set_word with "Hp"). iIntros "Hp".
    iApply (wps_uj_save _ _ _ _ i64 old P with "Hread Hp HP Ho"). iIntros "Hp HP Ho".
    wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Ho"). iIntros (v Hold) "Ho".
    iApply wp_right_operand. iApply (wp_read_integer with "Hb"). iIntros (k Hn) "Hb".
    iDestruct (forget_integer with "Ho") as "Ho".
    iApply (wp_int_eq _ _ _ _ _ _ Hold Hn). iNext.
    iSpecialize ("Hpick" with "Hslot HP"). destruct (bool_decide (old = n)).
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump. iApply wps_return.
      by iApply (ur_finish _ pv p n with "[$Ha $Hb $Hp $Ho] Htemps Hpick").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump.
      by iApply ("Hnext" $! s p with "[$Ha $Hb $Hp $Ho] Htemps Hpick").
  Qed.
End Start.
