From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import IntegerCell Probe SequenceCheck LongWord UnicodeJoinProbe
  UnicodeEqualExpression UnicodeUTF8EqualCode.

Local Open Scope Z_scope.

Definition ue_low_high a :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (BinOp (LeOp i32) (IntOp u32) (IntOp u32) (ue_literal 55296) (ue_ch a))
    (BinOp (LeOp i32) (IntOp u32) (IntOp u32) (ue_ch a) (ue_literal 57343)).

Section Surrogate.
  Context `{!refinedcG Σ}.

  Lemma read_ue_le (P : iProp Σ) a b n m :
    uj_value P a u32 n -∗ uj_value P b u32 m -∗
    reads_flag P (BinOp (LeOp i32) (IntOp u32) (IntOp u32) a b) (n <=? m).
  Proof.
    iIntros "#Ha #Hb !>" (Φ) "HP Hnext".
    iApply wp_left_operand. iApply ("Ha" with "HP"). iIntros (v Hv) "HP".
    iApply wp_right_operand. iApply ("Hb" with "HP"). iIntros (w Hw) "HP".
    iApply (wp_int_le _ _ _ _ _ _ Hv Hw). iNext.
    iApply ("Hnext" with "[] HP"). rewrite i2v_bool_Some.
    destruct (Z.leb_spec n m); [by rewrite bool_decide_true|rewrite bool_decide_false; [done|lia]].
  Qed.

  Lemma read_ue_surrogate a c :
    ⊢ reads_flag (integer_field a u32 c) (ue_low_high a) (surrogate c).
  Proof.
    iApply flag_and.
    - iApply read_ue_le; [iApply read_ue_literal; done|iApply read_ue_ch].
    - iIntros "!> _". iApply read_ue_le; [iApply read_ue_ch|iApply read_ue_literal; done].
  Qed.

  Theorem wp_Py_UNICODE_IS_SURROGATE api v c :
    val_to_Z v u32 = Some c ->
    fntbl_entry api impl_Py_UNICODE_IS_SURROGATE -∗
    WP Call (Val api) [Val v] {{ r, ⌜val_to_Z r i32 = Some (bool_to_Z (surrogate c))⌝ }}.
  Proof.
    iIntros (Hv) "Hfn". iApply (wp_call (val_of_loc api) [v] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [exact (val_to_Z_length _ _ _ Hv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]".
      iExists (λ r, (a ↦|it_layout u32| ∗
        ⌜val_to_Z r i32 = Some (bool_to_Z (surrogate c))⌝)%I).
      iSplitL; last first. { iIntros (v') "[Ha Hv]". by iFrame. }
      iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iPoseProof (read_ue_surrogate a c) as "#Htest".
      iApply ("Htest" with "[Ha]").
      { iSplit; first done. iExists v. by iFrame. }
      iIntros (r Hr) "Ha". iApply wps_return.
      iSplit; last done. by iApply forget_integer.
  Qed.

  Lemma ue_surrogate_call api a c :
    fntbl_entry api impl_Py_UNICODE_IS_SURROGATE -∗
    reads_flag (integer_field a u32 c) (Call (Val api) [ue_ch a]) (surrogate c).
  Proof.
    iIntros "#Hfn !>" (Φ) "Ha Hnext".
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_read_integer with "Ha"). iIntros (v Hv) "Ha".
    iPoseProof (wp_Py_UNICODE_IS_SURROGATE _ _ _ Hv with "Hfn") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r Hr). by iApply ("Hnext" with "[] Ha").
  Qed.
End Surrogate.
