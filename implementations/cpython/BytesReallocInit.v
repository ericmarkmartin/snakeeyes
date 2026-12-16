From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Indexed Stack Branch Unary Memory.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UCS4Widen UCS4Start
  Increment CountWord GCReference GCHeader InitFrame InitVar ReferenceTrace ReferenceCreate
  BytesNewFrame BytesNewRow BytesNewHash BytesReallocCode BytesReallocFrame BytesReallocGuard.
Require SnakeEyes.CPython.BytesNewCode SnakeEyes.CPython.InitCode SnakeEyes.CPython.GCNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition br_initial e := initial_ref (header_code (bn_init (br_new e))).

Section Initialize.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition br_initializers e :=
    (fntbl_entry (br_reset e) (impl__Py_NewReferenceNoTotal (br_initial e)) ∗
      fntbl_entry (br_initial e) (GCNewCode.impl_new_reference (bn_runtime (br_new e))) ∗
      fntbl_entry (InitFrame.set_size (bn_init (br_new e))) InitCode.impl_Py_SET_SIZE ∗
      fntbl_entry (bn_hash (br_new e)) BytesNewCode.impl_set_ob_shash)%I.

  Definition br_fields q n :=
    (loc_in_bounds q 40 ∗ size_space q ∗
      (q +ₗ 24) ↦|it_layout i64| ∗ bytes_end q n ↦|it_layout u8|)%I.

  Definition br_filled q n :=
    (size_word q (Z.of_nat n) ∗ integer_field (q +ₗ 24) i64 (-1) ∗
      bytes_end q n ↦ [zero_byte])%I.

  (* The slot is reread after _Py_NewReferenceNoTotal. Even a create
     callback that replaces this pointer must give access to the fields
     CPython is about to overwrite on the object now in the slot. *)
  Definition br_resume pv n Φ :=
    (∃ q, pointer_word pv q ∗ br_fields q n ∗
      (pointer_word pv q -∗ br_filled q n -∗ Φ (i2v 0 i32)))%I.

  Lemma wps_br_initialize e s pv n p old q hook Φ :
    br_initializers e -∗ br_saved s pv (Z.of_nat n) p old -∗
    pointer_word pv q -∗ count_space q -∗ tracer_state (bn_runtime (br_new e)) hook -∗
    (pointer_word pv q -∗ low_count q 1 -∗ upper_half q -∗
      tracer_state (bn_runtime (br_new e)) hook -∗ tracer_visit hook q false (br_resume pv n Φ)) -∗
    WPs Goto "#11" {{ br_blocks e s, br_post s Φ }}.
  Proof.
    iIntros "(Href & Hworker & Hset & Hhash) ([Ha Hb] & Hv & Ho & Htr & Hd & Hsv)
      Hp Hcount Hstate Hvisit".
    br_jump. br_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cursor (br_pv s) pv) as "#Hlocal".
    iPoseProof (read_word _ _ _ q with "Hlocal") as "#Hread".
    iApply ("Hread" with "[$Ha $Hp]"). iIntros "[Ha Hp]".
    iEval (rewrite br_same_reference) in "Href".
    iPoseProof (wp__Py_NewReference_trace with "Href Hworker Hcount Hstate (Hvisit Hp)") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (r) "(%u & Hp & (#Hbound & Hsize & Hfield & Hz) & Hnext)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iPoseProof (read_word _ _ _ u with "Hlocal") as "#Hslot".
    iPoseProof (read_cast with "Hslot") as "#Hcast".
    iApply ("Hcast" with "[$Ha $Hp]"). iIntros "[Ha Hp]".
    iApply (wps_set_word with "Hsv"). iIntros "Hsv".
    iPoseProof (read_cursor (br_sv s) u) as "#Hptr".
    iPoseProof (read_cast with "Hptr") as "#Harg".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Harg" with "Hsv"). iIntros "Hsv".
    iApply (wp_read_integer with "Hb"). iIntros (v Hn) "Hb".
    iPoseProof (wp_Py_SET_SIZE _ _ _ _ Hn with "Hset Hsize") as "Hwrite".
    iApply (wp_wand with "Hwrite"). iIntros (w) "Hsize".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply (wps_bytes_end with "Hbound Hsv Hb Hz"). iIntros "Hsv Hb Hz".
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply ("Hptr" with "Hsv"). iIntros "Hsv".
    iApply wp_operand. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
    iApply (wp_cast_int _ _ (i2v (-1) i64) (-1)); [done|done|]. iNext.
    iPoseProof (wp_set_ob_shash _ _ (i2v (-1) i64) (-1) ltac:(done)
      with "Hhash Hbound Hfield") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (x) "Hfield".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply wps_return. iPoseProof (forget_word with "Hsv") as "Hsv".
    iApply (br_saved_done s pv (Z.of_nat n) p old with "[$Ha $Hb $Hv $Ho $Htr $Hd $Hsv]").
    by iApply ("Hnext" with "Hp [$Hsize $Hfield $Hz]").
  Qed.
End Initialize.
