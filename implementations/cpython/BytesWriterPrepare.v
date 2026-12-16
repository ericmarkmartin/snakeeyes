From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveCells GCMalloc UCS4Widen BytesWriterCode
  BytesWriterRow BytesWriterDrop BytesWriterFrame BytesWriterFinish.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Prepare.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_writer_counter P addr p n Φ :
    reads_ptr P addr p -∗ P -∗ integer_field p i64 n -∗
    (∀ v, ⌜val_to_Z v i64 = Some n⌝ -∗ P -∗ integer_field p i64 n -∗ Φ v) -∗
    WP (use{IntOp i64} addr)%E {{ Φ }}.
  Proof.
    iIntros "#Haddr HP Hp Hnext". wp_bind. iApply ("Haddr" with "HP"). iIntros "HP".
    iApply (wp_read_integer with "Hp"). iIntros (v Hv) "Hp".
    by iApply ("Hnext" with "[] HP Hp").
  Qed.

  Lemma wps_prepare_grow e a b c d wr p cap used n Φ :
    has_layout_loc a void* -> 0 ≤ used -> 0 ≤ n -> used ≤ max_int i64 - n ->
    loc_in_bounds wr 552 -∗ a ↦ val_of_loc wr -∗ pointer_word b p -∗
    integer_field c i64 n -∗ d ↦|it_layout i64| -∗
    writer_capacity wr cap used -∗ prepare_effect e wr p cap used n Φ -∗
    WPs Goto "#2" {{ prepare_blocks e a b c d, prepare_post a b c d Φ }}.
  Proof.
    iIntros (Ha Hused Hn Hroom) "#Hbound Ha Hb Hc Hd [Hcap Hmin] Heffect".
    iPoseProof (read_local_member a wr struct_bytes_writer "min_size" Ha
      ltac:(by eexists) with "Hbound") as "#Hminimum".
    iPoseProof (read_local_member a wr struct_bytes_writer "allocated" Ha
      ltac:(by eexists) with "Hbound") as "#Hallocated".
    writer_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_writer_counter with "Hminimum Ha Hmin"). iIntros (m Hm) "Ha Hmin".
    iApply wp_right_operand. iApply (wp_read_integer with "Hc"). iIntros (v Hv) "Hc".
    have Hsize : used + n ∈ i64.
    { change (used ≤ 9223372036854775807 - n) in Hroom.
      change (-9223372036854775808 ≤ used + n ≤ 9223372036854775807). lia. }
    iApply (wp_int_arithop _ _ _ _ used n (used+n)); [done|done|done|done|].
    iIntros (u Hu). iNext. have Htotal := val_to_of_Z _ _ _ _ Hu.
    iApply (wps_set_integer _ _ _ _ _ _ _ Htotal with "Hd"). iIntros "Hd".
    wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Hd"). iIntros (w Hw) "Hd".
    iApply wp_right_operand.
    iApply (wp_writer_counter with "Hallocated Ha Hcap"). iIntros (r Hr) "Ha Hcap".
    iApply (wp_int_gt _ _ _ _ _ _ Hw Hr). iNext.
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (used + n > cap)))); first by apply i2v_bool_Some.
    iPoseProof (forget_integer with "Hc") as "Hc".
    rewrite /prepare_effect (bool_decide_false (used > max_int i64 - n)); last lia.
    case_bool_decide as Hresize.
    - iApply (wps_prepare_resize _ _ _ _ _ _ _ _ _ Ha with "Hbound Ha Hb Hc Hd").
      iIntros (v' Hv'). by iApply ("Heffect" with "[] [$Hcap $Hmin]").
    - writer_jump. iDestruct "Hb" as "[%Hb Hb]".
      iApply (wps_prepare_return _ _ _ _ _ _ _ _ _ Ha Hb with "Hbound Ha Hb Hc Hd").
      iExists p. iSplit; first by iPureIntro; apply val_to_of_loc.
      iSplitL "Hmin"; first by iApply forget_integer.
      iIntros "Hmin". by iApply ("Heffect" with "[$Hcap $Hmin]").
  Qed.

  (* A zero request returns the old pointer without touching either
     counter. The positive branch tests before adding the sizes. *)
  Theorem wp__PyBytesWriter_Prepare api e wr p v n cap used Φ :
    val_to_Z v i64 = Some n -> 0 ≤ n -> 0 ≤ used ≤ cap ->
    fntbl_entry api (prepare_body e) -∗ loc_in_bounds wr 552 -∗
    writer_capacity wr cap used -∗ prepare_effect e wr p cap used n Φ -∗
    WP prepare_call api wr p v {{ Φ }}.
  Proof.
    iIntros (Hv Hn Hused) "Hfn #Hbound [Hcap Hmin] Heffect".
    iApply (wp_prepare_frame _ _ _ _ _ _ _ Hv with "Hfn").
    iIntros (a b c d Ha) "Ha Hb Hc Hd".
    writer_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Hc"). iIntros (x Hx) "Hc".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (n = 0)))); first by apply i2v_bool_Some.
    destruct (bool_decide (n = 0)) eqn:Hzero; [apply bool_decide_eq_true_1 in Hzero|].
    - subst n. writer_jump. wps_bind. iApply (read_cursor with "Hb"). iIntros "Hb". iApply wps_return.
      iDestruct "Hmin" as "(%Halign & %m & %Hm & Hmin)".
      have [_ Hlimit] := val_to_Z_in_range _ _ _ Hm.
      rewrite /prepare_effect Z.add_0_r Z.sub_0_r !bool_decide_false; try lia.
      rewrite /prepare_post.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_word with "Hb") as "Hb".
      iPoseProof (forget_integer with "Hc") as "Hc". iFrame.
      iApply "Heffect". iFrame "Hcap". iSplit; first done. iExists m. by iFrame.
    - iPoseProof (read_local_member a wr struct_bytes_writer "min_size" Ha
        ltac:(by eexists) with "Hbound") as "#Hminimum".
      writer_jump. writer_jump. wps_bind. iApply wp_left_operand.
      iApply (wp_writer_counter with "Hminimum Ha Hmin"). iIntros (m Hm) "Ha Hmin".
      iApply wp_right_operand. iApply wp_right_operand.
      iApply (wp_read_integer with "Hc"). iIntros (j Hj) "Hc".
      have Hsub : max_int i64 - n ∈ i64.
      { have [_ Hmax] := val_to_Z_in_range _ _ _ Hv.
        change (n ≤ 9223372036854775807) in Hmax.
        change (-9223372036854775808 ≤ 9223372036854775807 - n ≤ 9223372036854775807). lia. }
      iApply (wp_int_arithop _ _ _ _ (max_int i64) n (max_int i64-n)); [done|done|done|done|].
      iIntros (r Hr). iNext.
      iApply (wp_int_gt _ _ _ _ _ _ Hm (val_to_of_Z _ _ _ _ Hr)). iNext.
      iApply (wps_if _ _ _ _ _ _ _ (bool_to_Z (bool_decide (used > max_int i64 - n))));
        first by apply i2v_bool_Some.
      destruct (bool_decide (used > max_int i64 - n)) eqn:Hoverflow;
        [apply bool_decide_eq_true_1 in Hoverflow|apply bool_decide_eq_false_1 in Hoverflow].
      + rewrite /prepare_effect bool_decide_true; last done.
        by iApply (wps_prepare_overflow _ _ _ _ _ _ _ _ _ Ha with
          "Ha Hb Hc Hd (Heffect [$Hcap $Hmin])").
      + writer_jump. by iApply (wps_prepare_grow _ _ _ _ _ _ _ _ _ _ _ Ha
          (proj1 Hused) Hn ltac:(lia) with "Hbound Ha Hb Hc Hd [$Hcap $Hmin] Heffect").
  Qed.
End Prepare.
