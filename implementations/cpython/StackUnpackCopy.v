From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Ssize IntBranch PointerArray.
From SnakeEyes.CPython Require Import ReserveCells ArrayCopy TupleSlots StackUnpackFrame StackUnpackPos.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Positional.
  Context `{!refinedcG Σ}.

  Lemma wps_su_pos_test dict e f i n Φ :
    number (su_index f) i -∗ number (su_nargs f) n -∗
    (number (su_index f) i -∗ number (su_nargs f) n -∗
      WPs Goto (if bool_decide (i < n) then "#5" else "#6")
        {{ su_blocks dict e f, Φ }}) -∗
    WPs Goto "#4" {{ su_blocks dict e f, Φ }}.
  Proof.
    iIntros "Hi Hn Hnext". iDestruct "Hi" as (v [Hi Hv]) "Hi".
    iDestruct "Hn" as (u [Hn Hu]) "Hn".
    su_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hi Hv with "Hi"). iIntros "Hi".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hn Hu with "Hn"). iIntros "Hn".
    iApply (wp_int_lt _ _ _ i n); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (i < n)); iApply ("Hnext" with "[Hi] [Hn]");
      [iExists v|iExists u|iExists v|iExists u]; by iFrame.
  Qed.

  (* The source can be NULL when there are no positional arguments.
     No read or pointer arithmetic on that source occurs in that case. *)
  Lemma wps_su_pos_copy dict e f src dst q pre pending R Φ :
    let xs := (pre ++ pending)%list in
    pointer_word (su_args f) src -∗ pointer_word (su_stack f) dst -∗
    number (su_index f) (length pre) -∗ number (su_nargs f) (length xs) -∗
    pointer_array src q xs -∗ inline_prefix dst (length xs) pre -∗
    copy_refs (su_retain e) pending R -∗
    (pointer_word (su_args f) src -∗ pointer_word (su_stack f) dst -∗
      su_index f ↦|it_layout i64| -∗ number (su_nargs f) (length xs) -∗
      pointer_array src q xs -∗ pointer_array dst 1 xs -∗ R -∗
      WPs Goto "#6" {{ su_blocks dict e f, Φ }}) -∗
    WPs Goto "#4" {{ su_blocks dict e f, Φ }}.
  Proof.
    revert pre. induction pending as [|y pending IH]; intros pre; cbn zeta;
      iIntros "Ha Hd Hi Hn Hsrc Hdst Hrefs Hnext";
      iApply (wps_su_pos_test with "Hi Hn"); iIntros "Hi Hn".
    - rewrite app_nil_r bool_decide_false; last lia.
      iPoseProof (number_layout with "Hi") as "Hi".
      iEval (rewrite inline_finish) in "Hdst".
      by iApply ("Hnext" with "Ha Hd Hi Hn Hsrc Hdst Hrefs").
    - have Hy : (pre ++ y :: pending)%list !! length pre = Some y
        by rewrite lookup_app_r // Nat.sub_diag.
      rewrite bool_decide_true; last by rewrite length_app length_cons; lia.
      iApply (wps_su_pos_item _ _ _ _ _ _ _ _ _ (copy_refs (su_retain e) pending R) _
        Hy with "Ha Hd Hi Hn Hsrc Hdst Hrefs").
      iIntros "Ha Hd Hi Hn Hsrc Hdst Hrefs".
      iApply (IH (pre ++ [y])%list with "Ha Hd [Hi] [Hn] [Hsrc] [Hdst] Hrefs [Hnext]").
      + by rewrite length_app /= Nat2Z.inj_add.
      + by rewrite -app_assoc.
      + by rewrite -app_assoc.
      + by rewrite -app_assoc.
      + by rewrite -app_assoc.
  Qed.
End Positional.
