From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Slices Unary Stack.
From SnakeEyes.CPython Require Import Payload ReserveCells IntegerCell UCS4Widen UnicodeJoinProbe
  UnicodeSliceFrame UnicodeSliceBounds UnicodeSliceMeasure UnicodeSliceBranches.

Local Open Scope Z_scope.

Section Substring.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ) (Φ : val -> iProp Σ).

  (* Clip only the upper bound. A full slice reaches the identity
     check before testing the sign or selecting an encoding. *)
  Theorem wp_PyUnicode_Substring api e p iv jv i j n P Φ :
    val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    fntbl_entry api (ul_body e) -∗ reads_size P (call_ptr (ul_length e) p) n -∗ P -∗
    (P -∗ ul_route e p i (Z.min j n) n Φ) -∗ WP slice_expr api (p,iv,jv) {{ Φ }}.
  Proof.
    iIntros (Hi Hj) "Hfn Hread HP Hnext".
    iApply (wp_ul_frame _ _ _ _ _ _ _ _ Hi Hj with "Hfn").
    iIntros (f) "Ha Hi Hj Hlocals Hn". ul_jump.
    iApply (wps_uj_save _ _ _ _ i64 n P with "Hread Ha HP Hn").
    iIntros "Ha HP Hn". wps_bind.
    iApply (wp_ul_minimum with "Hj Hn"). iIntros (endv Hend) "Hj Hn".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hend with "Hj"). iIntros "Hj".
    iSpecialize ("Hnext" with "HP"). wps_bind.
    iApply (read_ul_whole f i (Z.min j n) n with "[$Hi $Hj $Hn]"). iIntros (v Hv) "Hfields".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    iEval (rewrite /ul_route) in "Hnext". destruct (ul_whole i (Z.min j n) n).
    - ul_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (read_cursor with "Ha"). iIntros "Ha".
      iApply (wp_wand with "Hnext"). iIntros (r) "Hout". iApply wps_return.
      by iApply (ul_finish with "Ha Hfields Hlocals Hout").
    - ul_jump. by iApply (wps_ul_partial with "Ha Hfields Hlocals Hnext").
  Qed.
End Substring.
