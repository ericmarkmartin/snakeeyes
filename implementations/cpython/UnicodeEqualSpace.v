From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch IntBranch.
From SnakeEyes.CPython Require Import IntegerCell Probe SequenceCheck UnicodeJoinProbe
  UnicodeUTF8EqualCode UnicodeEqualEncoding UnicodeEqualMatch UnicodeEqualExpression
  UnicodeEqualSurrogate UnicodeEqualRange UnicodeEqualByte.

Local Open Scope Z_scope.

Definition ue_remaining a b w :=
  BinOp (LtOp i32) (IntOp ptrdiff_t) (IntOp ptrdiff_t) (ue_distance a b)
    (UnOp (CastOp (IntOp ptrdiff_t)) (IntOp i32)
      (Val (i2v (Z.of_nat (ue_count w)) i32))).

Definition ue_space_test a b w :=
  match w with UE1 => ue_test_end b a | _ => ue_remaining a b w end.

Definition ue_gate (api : loc) a b k w :=
  match w with
  | UE3 => LogicalOr (IntOp i32) (IntOp i32) i32
      (Call (Val api) [ue_ch k]) (ue_space_test a b w)
  | _ => ue_space_test a b w
  end.

Section Space.
  Context `{!refinedcG Σ}.

  Lemma read_ue_remaining a b q β bs i w :
    ue_range bs i ->
    ⊢ reads_flag (ue_span a b q β bs i) (ue_remaining a b w)
      (bool_decide (character_count (ue_rest bs i) < Z.of_nat (ue_count w))).
  Proof.
    intros Hr. iPoseProof (ue_ptr_diff a b q β _ _ Hr) as "#Hread".
    iIntros "!>" (Φ) "Hspan Hnext". rewrite /ue_remaining. iApply wp_left_operand.
    iApply ("Hread" with "Hspan"). iIntros (v Hv) "Hspan".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v (Z.of_nat (ue_count w)) ptrdiff_t)
      (Z.of_nat (ue_count w))); [by destruct w|by destruct w|]. iNext.
    iApply (wp_int_lt _ _ _ _ (Z.of_nat (ue_count w)) _ Hv); first by destruct w.
    iNext. iApply ("Hnext" with "[] Hspan"). by rewrite i2v_bool_Some.
  Qed.

  Lemma read_ue_space a b q β bs i w :
    ue_range bs i ->
    ⊢ reads_flag (ue_span a b q β bs i) (ue_space_test a b w)
      (ue_space w (character_count (ue_rest bs i))).
  Proof.
    intros Hr. destruct w.
    2: exact (read_ue_remaining a b q β bs i UE2 Hr).
    2: exact (read_ue_remaining a b q β bs i UE3 Hr).
    2: exact (read_ue_remaining a b q β bs i UE4 Hr).
    destruct Hr as [[Hn Hi] Hsize]. rewrite /ue_space ue_rest_length.
    rewrite (bool_decide_ext (Z.of_nat (length bs - i) = 0) (length bs = i) ltac:(lia)).
    iApply (flag_access _ (ue_range_cells b a q β bs (length bs) i) with "[] []").
    - iIntros "!> (Ha & Hb & Hstr)".
      iSplitL "Ha Hb Hstr"; last first.
      { iIntros "(Hb & Ha & Hstr)". by iFrame. }
      by iFrame.
    - iApply ue_end_test; lia.
  Qed.

  (* Only the three-byte branch calls the surrogate test.
     Short-circuiting can reject before computing the pointer difference. *)
  Lemma read_ue_gate api a b k q β bs i c w :
    ue_range bs i -> fntbl_entry api impl_Py_UNICODE_IS_SURROGATE -∗
    reads_flag (ue_operands a b k q β bs i c) (ue_gate api a b k w)
      (ue_guard w c (character_count (ue_rest bs i))).
  Proof.
    iIntros (Hr) "#Hapi".
    iAssert (reads_flag (ue_operands a b k q β bs i c) (ue_space_test a b w)
      (ue_space w (character_count (ue_rest bs i)))) as "#Hspace".
    { iApply (flag_access _ (ue_span a b q β bs i) with "[] []").
      - iIntros "!> [Hc $]". iIntros "$". done.
      - by iApply read_ue_space. }
    destruct w; [iExact "Hspace"|iExact "Hspace"| |iExact "Hspace"].
    iApply (flag_or with "[] Hspace").
    iApply (flag_access _ (integer_field k u32 c) with "[] []").
    - iIntros "!> [$ Hspan]". iIntros "$". done.
    - by iApply ue_surrogate_call.
  Qed.
End Space.
