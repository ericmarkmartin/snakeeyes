From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import TruthOps GCMalloc UnicodeFromCode UnicodeDecode UnicodeSized.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record unicode_string_env := UnicodeStringEnv {
  str_overflow : loc; str_limit : loc; str_report : loc; str_stateful : loc; str_length : loc
}.

Definition unicode_string_body e :=
  impl_PyUnicode_FromString (str_overflow e) (str_limit e) (str_report e)
    (str_stateful e) (str_length e).

Section String.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition after_strlen e p Φ v :=
    (∃ n, ⌜val_to_Z v u64 = Some n⌝ ∗
      if decide (n > max_int i64) then
        WP text_set (str_report e) (str_overflow e) (str_limit e) {{ _, Φ (val_of_loc NULL_loc) }}
      else ∀ iv, ⌜val_to_Z iv i64 = Some n⌝ -∗
        WP stateful_call (str_stateful e) p iv NULL_loc NULL_loc {{ Φ }})%I.

  (* A successful length observation is unsigned. Only the branch in
     which the value fits Py_ssize_t performs the signed cast. *)
  Theorem wp_PyUnicode_FromString e api p Φ :
    fntbl_entry api (unicode_string_body e) -∗
    WP call_ptr (str_length e) p {{ after_strlen e p Φ }} -∗
    WP call_ptr api p {{ Φ }}.
  Proof.
    iIntros "Hfn Hlen".
    iApply (wp_one_local_layout (it_layout u64) "u" "size" with "Hfn"); [done|done|done|].
    iIntros (a m Ha) "Ha Hm".
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hlen"). iIntros (v) "Hnext".
    iDestruct "Hnext" as (n Hv) "Hnext".
    iApply (wps_store _ _ _ (IntOp u64) with "Hm"); first exact (val_to_Z_length _ _ _ Hv).
    iIntros (Hm) "Hm". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm". iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v (max_int i64) u64) (max_int i64)); [done|done|]. iNext.
    iApply (wp_int_gt _ _ _ n (max_int i64)); [done|done|]. iNext.
    destruct (decide (n > max_int i64)) as [Hlarge|Hfits].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. rewrite /AddrOf. iApply (wp_wand with "Hnext"). iIntros (u) "Hout".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm". by iFrame.
    - rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      have Hsigned : n ∈ i64.
      { have Hn := val_to_Z_in_range _ _ _ Hv. destruct Hn as [Hlo _].
        change (0 ≤ n) in Hlo. split; [change (-2^63 ≤ n)|]; lia. }
      iApply wps_goto; first done. iNext. iApply wps_goto; first done. iNext.
      rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply wp_operand. iApply (wp_int_local _ _ _ _ _ Hm Hv with "Hm"). iIntros "Hm".
      iApply (wp_integer_cast _ _ _ _ _ Hv Hsigned). iIntros (iv Hi).
      iApply @wp_value. iApply @wp_value.
      iApply (wp_wand with "(Hnext [//])"). iIntros (u) "Hout". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hm Hv with "Hm") as "Hm". by iFrame.
  Qed.
End String.
