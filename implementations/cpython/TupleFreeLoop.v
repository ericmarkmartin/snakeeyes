From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Ssize Branch PointerArray.
From SnakeEyes.CPython Require Import IndexBounds Countdown TupleArrayFrame TupleFreeCode
  TupleFreeFrame TupleFreeRead.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  (* Only the private slots are framed across an element release. The
     continuation may change the heap, thread state and even the bucket
     into which the tuple itself will subsequently be recycled. *)
  Fixpoint release_slots (api : loc) (xs : list loc) (P : iProp Σ) : iProp Σ :=
    match xs with
    | [] => P
    | x :: rest => release_slots api rest (WP call_ptr api x {{ _, P }})%I
    end.

  Lemma release_slots_snoc api xs x P :
    release_slots api (xs ++ [x]) P =
      (WP call_ptr api x {{ _, release_slots api xs P }})%I.
  Proof. revert P. induction xs as [|y xs IH]; cbn; [done|intro; apply IH]. Qed.

  Lemma wps_drop_test e f j Φ :
    number (df_index f) j -∗
    (number (df_index f) j -∗
      WPs Goto (if bool_decide (j >= 0) then "#7" else "#8") {{ drop_blocks e f, Φ }}) -∗
    WPs Goto "#6" {{ drop_blocks e f, Φ }}.
  Proof.
    iIntros "Hi Hnext". iDestruct "Hi" as (v [Hi Hv]) "Hi".
    drop_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hi Hv with "Hi"). iIntros "Hi".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_ge _ _ _ j 0); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (i2v_bool_Some _ _)).
    destruct (bool_decide (j >= 0)); iApply ("Hnext" with "[Hi]"); iExists v; by iFrame.
  Qed.

  Lemma wps_drop_element e f p xs (j : nat) x P Φ :
    has_layout_loc (df_op f) void* -> xs !! j = Some x ->
    loc_in_bounds p (ly_size struct_tupleobject) -∗
    df_op f ↦ val_of_loc p -∗ number (df_index f) j -∗ pointer_array (tuple_start p) 1 xs -∗
    WP call_ptr (td_xdec e) x {{ _, P }} -∗
    (df_op f ↦ val_of_loc p -∗ number (df_index f) (Z.of_nat j - 1) -∗
      pointer_array (tuple_start p) 1 xs -∗ P -∗ WPs Goto "#6" {{ drop_blocks e f, Φ }}) -∗
    WPs Goto "#7" {{ drop_blocks e f, Φ }}.
  Proof.
    iIntros (Ha Hx) "#Hp Ha Hi Hxs Hdrop Hnext".
    iPoseProof (read_drop_element _ (df_index f) _ _ _ _ Ha Hx with "Hp") as "#Harg".
    drop_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Harg" with "[$Ha $Hi $Hxs]"). iIntros "(Ha & Hi & Hxs)".
    iApply (wp_wand with "Hdrop"). iIntros (r) "HP".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iDestruct "Hi" as (v [Hi Hv]) "Hi".
    iApply (wps_index_predecrement _ _ _ _ _ _ Hi Hv ltac:(lia) with "Hi").
    iIntros (u Hu) "Hi". iApply ("Hnext" with "Ha [Hi] Hxs HP"). iExists u. by iFrame.
  Qed.

  Lemma wps_drop_loop e f p xs todo rest P Φ :
    has_layout_loc (df_op f) void* -> xs = (todo ++ rest)%list ->
    loc_in_bounds p (ly_size struct_tupleobject) -∗
    df_op f ↦ val_of_loc p -∗ number (df_index f) (Z.of_nat (length todo) - 1) -∗
    pointer_array (tuple_start p) 1 xs -∗ release_slots (td_xdec e) todo P -∗
    (df_op f ↦ val_of_loc p -∗ df_index f ↦|it_layout i64| -∗ pointer_array (tuple_start p) 1 xs -∗
      P -∗ WPs Goto "#8" {{ drop_blocks e f, Φ }}) -∗
    WPs Goto "#6" {{ drop_blocks e f, Φ }}.
  Proof.
    intros Ha. revert rest. induction todo as [|x todo IH] using rev_ind; intros rest Hxs.
    - iIntros "#Hp Ha Hi Hxs HP Hnext". iApply (wps_drop_test with "Hi").
      iIntros "Hi". rewrite bool_decide_false; last (cbn; lia).
      iPoseProof (number_layout with "Hi") as "Hi".
      by iApply ("Hnext" with "Ha Hi Hxs HP").
    - rewrite length_app release_slots_snoc.
      replace (Z.of_nat (length todo + length [x]) - 1) with (Z.of_nat (length todo))
        by (cbn; lia).
      have Hx : xs !! (length todo) = Some x.
      { rewrite Hxs -app_assoc. rewrite lookup_app_r; last done. by rewrite Nat.sub_diag. }
      iIntros "#Hp Ha Hi Hxs Hdrop Hnext". iApply (wps_drop_test with "Hi").
      iIntros "Hi". rewrite bool_decide_true; last lia.
      iApply (wps_drop_element _ _ _ _ _ _ _ _ Ha Hx with "Hp Ha Hi Hxs Hdrop").
      iIntros "Ha Hi Hxs HP". iApply (IH (x :: rest) with "Hp Ha Hi Hxs HP Hnext").
      by rewrite Hxs -app_assoc.
  Qed.
End Drop.
