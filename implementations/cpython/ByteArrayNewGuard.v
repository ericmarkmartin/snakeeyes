From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed IntBranch.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell UnicodeSized ByteArrayNewFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Guards.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  (* Neither boundary branch reads the input or allocates a bytearray. *)
  Lemma wp_array_new_guard e api src v n Φ :
    val_to_Z v i64 = Some n -> fntbl_entry api (array_new_body e) -∗
    (if bool_decide (n < 0) then
       WP text_set (an_set e) (an_system e) (an_negative e) {{ _, Φ (val_of_loc NULL_loc) }}
     else if bool_decide (n = max_int i64) then
       WP Call (Val (an_oom e)) [] {{ Φ }}
     else ∀ a b c d, pointer_word a src -∗ integer_field b i64 n -∗
       c ↦|it_layout i64| -∗ d ↦|void*| -∗
       WPs Goto "#2" {{ array_new_blocks e a b c d, array_new_post a b c d Φ }}) -∗
    WP call_index api src v {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hnext". iApply (wp_array_new_frame _ _ _ _ _ _ Hv with "Hfn").
    iIntros (a b c d) "Ha Hb Hc Hd". array_new_jump.
    wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hb"). iIntros (u Hu) "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ n 0); [done|done|]. iNext.
    case_bool_decide as Hneg.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. array_new_jump.
      wps_bind. iApply (wp_wand with "Hnext"). iIntros (r) "Hpost".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_word with "Ha") as "Ha".
      iPoseProof (forget_integer with "Hb") as "Hb". by iFrame.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. array_new_jump. array_new_jump.
      wps_bind. iApply wp_left_operand.
      iApply (wp_read_integer with "Hb"). iIntros (w Hw) "Hb".
      iApply (wp_int_eq _ _ _ _ (max_int i64) _ Hw); first done. iNext.
      case_bool_decide as Hmax.
      + iApply (wps_if _ _ _ _ _ _ _ 1); first done. array_new_jump.
        wps_bind. iApply (wp_wand with "Hnext"). iIntros (r) "Hpost". iApply wps_return.
        iPoseProof (forget_word with "Ha") as "Ha".
        iPoseProof (forget_integer with "Hb") as "Hb". by iFrame.
      + iApply (wps_if _ _ _ _ _ _ _ 0); first done. array_new_jump.
        by iApply ("Hnext" with "Ha Hb Hc Hd").
  Qed.
End Guards.
