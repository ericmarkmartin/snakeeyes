From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch Stack.
From SnakeEyes.CPython Require Import IndexBounds LongValue LongFields LongWord LongFrame LongFinish.

Local Open Scope string_scope.

Section Loop.
  Context `{!refinedcG Σ}.

  (* Shared predecrement in PyLong_AsSsize_t and long_hash. The
     counter starts nonnegative and the final subtraction produces -1. *)
  Lemma wps_digit_predecrement iloc iv i s Q (Φ : val -> iProp Σ) :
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

  (* Each iteration executes --i even when the loop is about to end.
     The last test sees -1 and consequently performs no digit read. *)
  Lemma wps_long_test env frame iv i (Φ : val -> iProp Σ) :
    long_frame_layout frame -> val_to_Z iv i64 = Some i -> 0 <= i ->
    digit_index frame ↦ iv -∗
    (∀ jv, ⌜val_to_Z jv i64 = Some (i - 1)%Z⌝ -∗ digit_index frame ↦ jv -∗
      WPs Goto (if bool_decide (i - 1 >= 0) then "#12" else "#15")
      {{ long_blocks env frame, Φ }}) -∗
    WPs Goto "#4" {{ long_blocks env frame, Φ }}.
  Proof.
    iIntros ((_ & Hi & _) Hiv Hlo) "Hi Hnext".
    long_jump. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    long_jump. iApply (wps_digit_predecrement _ _ _ _ _ _ Hi Hiv Hlo with "Hi").
    iIntros (jv Hj) "Hi". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hi Hj with "Hi"). iIntros "Hi". wp_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_ge _ _ _ (i - 1) 0); [done|done|]. iNext.
    iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (i - 1 >= 0)); by iApply ("Hnext" with "[] Hi").
  Qed.

  Definition long_work frame p iv xv : iProp Σ :=
    (digit_index frame ↦ iv ∗ current_word frame ↦ xv ∗
     previous_word frame ↦|it_layout u64| ∗ long_local frame ↦ val_of_loc p)%I.

  Lemma long_finish_stack frame p iv i sv xv :
    long_frame_layout frame -> val_to_Z iv i64 = Some i ->
    long_arg frame ↦|void*| -∗ current_sign frame ↦ sv -∗ long_work frame p iv xv -∗
    long_last frame sv xv.
  Proof.
    iIntros ((_ & Hi & _ & _ & Hv & _) Hiv) "Ha Hs (Hi & Hx & Hp & Hv)".
    iPoseProof (forget_int _ _ _ _ Hi Hiv with "Hi") as "Hi".
    iPoseProof (forget_pointer _ _ Hv with "Hv") as "Hv". by iFrame.
  Qed.

  Lemma wps_long_step env frame p iv i xv x d (Φ : val -> iProp Σ) :
    long_frame_layout frame -> val_to_Z iv i64 = Some i ->
    val_to_Z xv u64 = Some x -> digit_ok d ->
    long_work frame p iv xv -∗ digit_cell p i d -∗
    (∀ u, ⌜val_to_Z u u64 = Some (append_digit x d)⌝ -∗
      long_work frame p iv u -∗ digit_cell p i d -∗
      WPs Goto (if loses_bits x d then "#13" else "#14") {{ long_blocks env frame, Φ }}) -∗
    WPs Goto "#12" {{ long_blocks env frame, Φ }}.
  Proof.
    iIntros ((_ & Hi & Hp & Hx & Hv & _) Hiv Hxv Hd) "(Hi & Hx & Hp & Hv) Hcell Hnext".
    long_jump. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hx Hxv with "Hx"). iIntros "Hx".
    iApply (wps_store _ _ _ (IntOp u64) with "Hp"); first exact (val_to_Z_length _ _ _ Hxv).
    iIntros (_) "Hp". wps_bind.
    iApply (wp_append_digit _ _ _ _ _ _ _ _ _ _ Hx Hv Hi Hxv Hiv Hd with "Hx Hv Hi Hcell").
    iIntros (u Hu) "Hx Hv Hi Hcell".
    iPoseProof (forget_int _ _ _ _ Hx Hxv with "Hx") as "Hx".
    iApply (wps_store _ _ _ (IntOp u64) with "Hx"); first exact (val_to_Z_length _ _ _ Hu).
    iIntros (_) "Hx". wps_bind.
    iPoseProof (read_lost_bits _ _ _ _ _ _ Hx Hp Hu Hxv) as "#Htest".
    iApply ("Htest" with "[$Hx $Hp]"). iIntros (v Hv') "[Hx Hp]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv').
    iPoseProof (forget_int _ _ _ _ Hp Hxv with "Hp") as "Hp".
    destruct (loses_bits x d); by iApply ("Hnext" with "[] [$Hi $Hx $Hp $Hv] Hcell").
  Qed.

  (* The induction variable is the unread prefix of ob_digit, stored
     here in descending index order. A successful shift extends the
     exact magnitude. A lost bit proves overflow for every suffix. *)
  Lemma wps_long_loop env frame p ds sv s iv i xv x (Φ : val -> iProp Σ) :
    long_frame_layout frame -> val_to_Z sv i32 = Some s -> nonzero_sign s ->
    val_to_Z iv i64 = Some i -> i = Z.of_nat (length ds) ->
    val_to_Z xv u64 = Some x -> Forall digit_ok ds ->
    long_arg frame ↦|void*| -∗ current_sign frame ↦ sv -∗ long_work frame p iv xv -∗
    digit_cells p i ds -∗ (digit_cells p i ds -∗ long_exit env frame (magnitude x ds * s) Φ) -∗
    WPs Goto "#4" {{ long_blocks env frame, long_post frame Φ }}.
  Proof.
    revert iv i xv x. induction ds as [|d ds IH].
    all: intros iv i xv x Hl Hsv Hs Hiv Hlen Hxv Hds;
      iIntros "Ha Hs (Hi & Hx & Hp & Hv) Hcells Hexit";
      iApply (wps_long_test _ _ _ _ _ Hl Hiv ltac:(lia) with "Hi");
      iIntros (jv Hjv) "Hi".
    - rewrite bool_decide_false; last by simpl in Hlen; lia. long_jump.
      iPoseProof (long_finish_stack _ _ _ _ _ _ Hl Hjv with "Ha Hs [$Hi $Hx $Hp $Hv]") as "Hlast".
      by iApply (wps_long_finish _ _ _ _ _ _ _ Hl Hsv Hxv Hs with "Hlast (Hexit Hcells)").
    - have Hprev : (i - 1)%Z = Z.of_nat (length ds) by rewrite length_cons Nat2Z.inj_succ in Hlen; lia.
      rewrite bool_decide_true; last lia.
      apply Forall_cons in Hds as [Hd Htail].
      iDestruct "Hcells" as "[Hcell Htail]".
      iApply (wps_long_step _ _ _ _ _ _ _ _ _ Hl Hjv Hxv Hd with "[$Hi $Hx $Hp $Hv] Hcell").
      iIntros (u Hu) "Hwork Hcell". destruct (loses_bits x d) eqn:Hlost.
      + long_jump.
        have Hoverflow := lost_bits_overflow x d ds s (val_to_Z_in_range _ _ _ Hxv) Hd Htail Hs Hlost.
        iPoseProof (long_finish_stack _ _ _ _ _ _ Hl Hjv with "Ha Hs Hwork") as "Hlast".
        iPoseProof (long_last_stack _ _ _ _ _ Hl Hsv Hu with "Hlast") as "Hstack".
        by iApply (long_overflow _ _ _ _ Hoverflow with "Hstack (Hexit [$Hcell $Htail])").
      + long_jump.
        iApply (IH jv (i - 1)%Z u (append_digit x d) Hl Hsv Hs Hjv Hprev Hu Htail
          with "Ha Hs Hwork Htail").
        iIntros "Htail". rewrite (append_digit_exact _ _ Hd Hlost).
        by iApply ("Hexit" with "[$Hcell $Htail]").
  Qed.
End Loop.
