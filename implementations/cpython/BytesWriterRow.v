From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import IntegerCell UTF8FillFrame UTF8FillBuffer BytesWriterCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition writer_field p field := p at{struct_bytes_writer}ₗ field.
Definition small_start p := writer_start p WriterSmall.

Lemma writer_layout p :
  writer_field p "buffer" = p ∧ writer_field p "allocated" = p +ₗ 8 ∧
  writer_field p "min_size" = p +ₗ 16 ∧ writer_field p "use_small_buffer" = p +ₗ 32 ∧
  writer_field p "small_buffer" = small_start p ∧ small_start p = p +ₗ 36 ∧
  ly_size struct_bytes_writer = 552%nat.
Proof. split; last done. change (p +ₗ 0 = p). by rewrite shift_loc_0. Qed.

Section Row.
  Context `{!refinedcG Σ}.

  Definition writer_capacity wr cap n :=
    (integer_field (wr +ₗ 8) i64 cap ∗ integer_field (wr +ₗ 16) i64 n)%I.

  (* The buffer pointer is represented by eight bytes of zeros.
     Treat it separately from a pointer written by a PtrOp store. *)
  Definition writer_fixed wr :=
    (⌜has_layout_loc wr void*⌝ ∗ loc_in_bounds wr 552 ∗
      wr ↦ NULL_bytes ∗ (wr +ₗ 24) ↦ replicate 8 zero_byte)%I.

  Definition writer_header wr cap n flag :=
    (writer_fixed wr ∗ writer_capacity wr cap n ∗ integer_field (wr +ₗ 32) i32 flag)%I.

  (* Exclude the trailing padding from the accessible array. *)
  Definition writer_area wr :=
    (∃ raw pad, ⌜length raw = 512%nat ∧ length pad = 4%nat⌝ ∗
      small_start wr ↦ raw ∗ (wr +ₗ 548) ↦ pad)%I.

  Definition writer_initial wr := (writer_header wr 0 0 0 ∗ writer_area wr)%I.
  Definition writer_reserved wr n := writer_header wr 512 n 1.

  Lemma open_writer wr :
    writer_slot wr -∗
      ∃ raw, ⌜length raw = 36%nat⌝ ∗ wr ↦ raw ∗
        (wr ↦ replicate 36 zero_byte -∗ writer_initial wr).
  Proof.
    iDestruct 1 as (data Hlen Hlayout) "Hdata".
    change (length data = 552%nat) in Hlen.
    iDestruct (heap_mapsto_loc_in_bounds with "Hdata") as "#Hb".
    have Htake : length (take 36 data) = 36%nat by rewrite length_take; lia.
    have Harray : length (take 512 (drop 36 data)) = 512%nat by rewrite length_take length_drop; lia.
    have Hpad : length (drop 512 (drop 36 data)) = 4%nat by rewrite !length_drop; lia.
    iEval (rewrite -{1}(take_drop 36 data) heap_mapsto_app Htake) in "Hdata".
    iDestruct "Hdata" as "[Hprefix Hsuffix]".
    iExists (take 36 data). iFrame "Hprefix". iSplit; first done.
    iIntros "Hz". iSplitR "Hsuffix"; last first.
    { iExists (take 512 (drop 36 data)), (drop 512 (drop 36 data)).
      iSplit; first done.
      iEval (rewrite -{1}(take_drop 512 (drop 36 data)) heap_mapsto_app Harray
        shift_loc_assoc) in "Hsuffix". done. }
    have Hcap : has_layout_loc (wr +ₗ 8) (it_layout i64) by exact (has_layout_ly_offset wr 8 _ Hlayout).
    have Hmin : has_layout_loc (wr +ₗ 16) (it_layout i64) by exact (has_layout_ly_offset wr 16 _ Hlayout).
    have Hflag : has_layout_loc (wr +ₗ 32) (it_layout i32).
    { eapply has_layout_loc_trans; first exact (has_layout_ly_offset wr 32 _ Hlayout). change (2 ≤ 3)%nat. lia. }
    have Hz : replicate 36 zero_byte =
      (NULL_bytes ++ NULL_bytes ++ NULL_bytes ++ replicate 8 zero_byte ++ replicate 4 zero_byte)%list by done.
    iEval (rewrite Hz !heap_mapsto_app !shift_loc_assoc) in "Hz".
    iDestruct "Hz" as "(Hptr & Hcap & Hmin & Hmisc & Hflag)".
    iSplitL "Hptr Hmisc".
    { rewrite /writer_fixed Hlen. by iFrame "∗ Hb". }
    rewrite /writer_capacity. iSplitR "Hflag"; [iSplitL "Hcap"|].
    - iSplit; first done. iExists NULL_bytes. by iFrame.
    - iSplit; first done. iExists NULL_bytes. by iFrame.
    - iSplit; first done. iExists (replicate 4 zero_byte). by iFrame.
  Qed.

  Lemma close_writer wr cap n flag :
    writer_header wr cap n flag -∗ writer_area wr -∗ writer_slot wr.
  Proof.
    iIntros "((%Halign & _ & Hp & Hmisc) & [Hcap Hmin] & Hflag) (%raw & %pad & %Hlength & Hraw & Hpad)".
    destruct Hlength as [Hraw Hpad].
    iDestruct "Hcap" as "(_ & %capacity & %Hcapacity & Hcap)".
    iDestruct "Hmin" as "(_ & %minimum & %Hminimum & Hmin)".
    iDestruct "Hflag" as "(_ & %small & %Hsmall & Hflag)".
    have Hcap := val_to_Z_length _ _ _ Hcapacity.
    have Hmin := val_to_Z_length _ _ _ Hminimum.
    have Hflag := val_to_Z_length _ _ _ Hsmall.
    iExists (NULL_bytes ++ capacity ++ minimum ++ replicate 8 zero_byte ++ small ++ raw ++ pad)%list.
    iSplit.
    { iPureIntro. rewrite /has_layout_val !length_app Hcap Hmin Hflag Hraw Hpad. done. }
    iSplit; first done. rewrite !heap_mapsto_app Hcap Hmin Hflag Hraw !shift_loc_assoc.
    by iFrame.
  Qed.
End Row.
