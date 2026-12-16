From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen TruthOps ByteArrayConcatFrame
  ByteArrayConcatLength ByteArrayConcatSum BytesConcatFrame BytesAppendFrame BytesAppendLength
  BytesAppendCopy.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Resize.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (n m : nat).

  (* The only state handed to the callee here is the exported length.
     The application supplies ownership of the old destination and the
     rest of the descriptor, and recovers exactly the branch it needs. *)
  Definition ip_resize e view pv n m Φ :=
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (n + m))⌝ -∗
      ac_length view (Z.of_nat m) -∗ WP call_index (bc_resize e) pv v {{ r,
        ∃ code, ⌜val_to_Z r i32 = Some code⌝ ∗
          if bool_decide (code < 0) then ip_error e view pv Φ else ip_fill e view pv n Φ }})%I.

  Lemma wps_ip_resize e s pv n m Φ :
    Z.of_nat (n + m) ≤ max_int i64 ->
    ip_saved s pv n -∗ ac_length (bc_view s) (Z.of_nat m) -∗
    ip_resize e (bc_view s) pv n m Φ -∗
    WPs Goto "#15" {{ bc_blocks e s, bc_post s Φ }}.
  Proof.
    iIntros (Hlimit) "[(Ha & Hb & Ht) Hn] Hm Hresize".
    bc_jump. bc_jump. wps_bind.
    iApply wp_left_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_ac_plus_from (ip_size s) _ _ _ _ _ Hlimit with "[] Hn Hm"); first iApply read_ip_size.
    iIntros (v Hv) "Hn Hm".
    iApply (wp_wand with "(Hresize [] Hm)"); first done.
    iIntros (r) "(%code & %Hr & Hnext)".
    iApply (wp_order _ _ _ code 0 false _ Hr); first done. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (code < 0)).
    - bc_jump. by iApply (wps_ip_error e s pv n with "[$Ha $Hb $Ht $Hn] Hnext").
    - by iApply (wps_ip_copy e s pv n with "[$Ha $Hb $Ht $Hn] Hnext").
  Qed.
End Resize.
