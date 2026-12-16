From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.CAPI Require Import Forward Stack Branch.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck Probe Payload FeatureSizes
  ContainerCode UnicodeDataCode UnicodeState UnicodeFlags UnicodeModifiable UnicodeWriteFrame
  ArgumentFrame IndexBounds.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition write_rejected flags n :=
  (negb (feature flags (1 ≪ 28)) || bool_decide (0 = flag_bit n 5))%bool.

Definition reject_expr e (a : loc) :=
  LogicalOr (IntOp i32) (IntOp i32) i32 (lacks_feature (wr_feature e) (wr_type e) 28 a)
    (BinOp (EqOp i32) (IntOp u32) (IntOp u32)
      (UnOp (CastOp (IntOp u32)) (IntOp i32) (i2v 0 i32))
      (Call (Val (wr_compact e)) [UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E])).

Definition write_start flags s len i :=
  if write_rejected flags (wi_byte s) then "#11" else
  if in_range i len then "#2" else "#9".

Section Guard.
  Context `{!refinedcG Σ}.

  Definition write_checks e :=
    (fntbl_entry (wr_type e) impl_Py_TYPE ∗
      fntbl_entry (wr_feature e) impl_PyType_HasFeature ∗
      fntbl_entry (wr_compact e) impl_snakeeyes_unicode_compact ∗
      fntbl_entry (wr_length e) impl_PyUnicode_GET_LENGTH)%I.

  Definition write_header p s flags len :=
    (modify_fields p s ∗ type_flags (wi_type s) flags ∗ unicode_length p len)%I.

  Lemma read_write_rejected e a p t flags n :
    has_layout_loc a void* -> write_checks e -∗
    reads_flag (((a ↦ val_of_loc p ∗ object_type p t) ∗ type_flags t flags) ∗ state_byte p n)
      (reject_expr e a) (write_rejected flags n).
  Proof.
    iIntros (Ha) "(#Htype & #Htest & #Hcompact & _)". iApply flag_or.
    - iApply (flag_access _ ((a ↦ val_of_loc p ∗ object_type p t) ∗ type_flags t flags)%I with "[] []").
      + iIntros "!> [HP Hstate]". iFrame "HP". iIntros "HP". iFrame.
      + iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
        iPoseProof (read_feature_bit _ _ _ t flags 28 ltac:(done) ltac:(done) ltac:(done)
          with "Htest Hget") as "#Hread".
        by iApply (flag_negate with "Hread").
    - iIntros "!>" (Φ) "(((Ha & Htypeptr) & Hflags) & Hstate) Hnext".
      iApply wp_left_operand. iApply (wp_cast_int _ _ (i2v 0 u32) 0); [done|done|]. iNext.
      iApply wp_right_operand. iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply wp_cast_loc; first apply val_to_of_loc. iNext.
      iPoseProof (wp_snakeeyes_unicode_compact with "Hcompact Hstate") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (v) "[%Hv Hstate]".
      iApply (wp_int_eq _ _ _ 0 (flag_bit n 5)); [done|done|]. iNext.
      iApply ("Hnext" with "[] [$Ha $Htypeptr $Hflags $Hstate]"). by rewrite i2v_bool_Some.
  Qed.

  (* Neither an invalid layout nor a bad index reaches the uniqueness
     check. The signed lower-bound test also guards the length read. *)
  Lemma wp_write_checked e api p iv cv i ch s flags len Φ :
    val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch -> 0 ≤ len ->
    fntbl_entry api (write_body e) -∗ write_checks e -∗ write_header p s flags len -∗
    (∀ a j x, ⌜write_layout a j x⌝ -∗ write_args a j x p iv cv -∗ write_header p s flags len -∗
      WPs Goto (write_start flags s len i) {{ write_blocks e a j x, write_post a j x p iv cv Φ }}) -∗
    WP unicode_write api p iv cv {{ Φ }}.
  Proof.
    iIntros (Hi Hc Hlen) "Hfn #Hchecks ((Hlo & Hhi & Hhash & Hstate & Htype) & Hflags & Hlen) Hnext".
    iApply (wp_argument_frame [("unicode", PtrOp); ("index", IntOp i64); ("ch", IntOp u32)]
      _ api [val_of_loc p; iv; cv] with "Hfn"); [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "(Ha & Hj & Hx & _)".
    iPoseProof (read_write_rejected e arg p (wi_type s) flags (wi_byte s) Harg
      with "Hchecks") as "#Hcheck".
    write_jump. wps_bind. iApply ("Hcheck" with "[$Ha $Htype $Hflags $Hstate]").
    iIntros (v Hv) "(((Ha & Htype) & Hflags) & Hstate)".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    iEval (rewrite /write_start) in "Hnext".
    destruct (write_rejected flags (wi_byte s)).
    - by iApply ("Hnext" $! arg arg0 arg1 with "[] [$Ha $Hj $Hx] [$Hlo $Hhi $Hhash $Hstate $Htype $Hflags $Hlen]").
    - write_jump. write_jump.
      iPoseProof "Hchecks" as "(_ & _ & _ & #Hsize)".
      iPoseProof (read_PyUnicode_GET_LENGTH _ p len with "Hsize") as "#Hread".
      iPoseProof (read_bounds_with _ TuplePayload NULL_loc _ _ _ _ _ _ _ Harg Harg0 Hi Hlen
        with "Hread []") as "#Hbounds"; first done.
      wps_bind. iApply ("Hbounds" with "[$Hj $Ha $Hlen]").
      iIntros (r Hr) "(Hj & Ha & Hlen)". iApply (wps_if _ _ _ _ _ _ _ _ Hr).
      iSpecialize ("Hnext" $! arg arg0 arg1 with "[] [$Ha $Hj $Hx]
        [$Hlo $Hhi $Hhash $Hstate $Htype $Hflags $Hlen]"); first done.
      destruct (in_range i len); last done. by write_jump.
  Qed.
End Guard.
