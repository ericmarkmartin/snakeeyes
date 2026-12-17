From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Forward Stack Branch.
From SnakeEyes.CPython Require Import UnicodeReadCode UnicodeUnit ArgumentFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition unicode_fetch (api : loc) (kind : val) (base : loc) (iv : val) :=
  Call (Val api) [Val kind; Val base; Val iv].

Ltac read_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Fetch.
  Context `{!refinedcG Σ}.

  Lemma wps_kind_eq k v n lit join yes no Q Φ :
    has_layout_loc k (it_layout i32) -> val_to_Z v i32 = Some n ->
    val_to_Z (i2v lit i32) i32 = Some lit ->
    k ↦ v -∗
    (k ↦ v -∗ WPs (if decide (n = lit) then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, join}: BinOp (EqOp i32) (IntOp i32) (IntOp i32)
       (use{IntOp i32} (Val k)) (i2v lit i32) then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Hk Hv Hlit) "Hk Hnext". wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hk Hv with "Hk"). iIntros "Hk".
    iApply (wp_int_eq _ _ _ n lit); [done|done|]. iNext.
    destruct (decide (n = lit)).
    - rewrite bool_decide_true; last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. by iApply "Hnext".
    - rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. by iApply "Hnext".
  Qed.

  (* PyUnicode_READ is an unchecked inline helper. Its caller supplies
     the correct width and the element at this exact physical address. *)
  Theorem wp_PyUnicode_READ_from api kv width base iv i c (P : iProp Σ) :
    val_to_Z kv i32 = Some (unit_kind width) -> val_to_Z iv i64 = Some i ->
    fntbl_entry api impl_PyUnicode_READ -∗ unit_loan P base width i c -∗ P -∗
    WP unicode_fetch api kv base iv {{ v,
      ⌜val_to_Z v u32 = Some c⌝ ∗ P }}.
  Proof.
    iIntros (Hkv Hi) "#Hfn Hloan Hunit".
    iApply (wp_argument_frame [("kind", IntOp i32); ("data", PtrOp); ("index", IntOp i64)]
      _ api [kv; val_of_loc base; iv] with "Hfn"); [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "(Hk & Hd & Hj & _)".
    read_jump. iApply (wps_kind_eq _ _ _ 1 _ _ _ _ _ Harg Hkv with "Hk"); first done.
    iIntros "Hk". destruct width.
    - read_jump. wps_bind.
      iApply (wp_widen_unit_from _ _ _ ByteWidth _ _ _ _ _ Harg0 Harg1 Hi with "Hloan Hd Hj Hunit").
      iIntros (v Hv) "Hd Hj Hunit". iApply wps_return. by iFrame.
    - read_jump. read_jump.
      iApply (wps_kind_eq _ _ _ 2 _ _ _ _ _ Harg Hkv with "Hk"); first done.
      iIntros "Hk". read_jump. wps_bind.
      iApply (wp_widen_unit_from _ _ _ ShortWidth _ _ _ _ _ Harg0 Harg1 Hi with "Hloan Hd Hj Hunit").
      iIntros (v Hv) "Hd Hj Hunit". iApply wps_return. by iFrame.
    - read_jump. read_jump.
      iApply (wps_kind_eq _ _ _ 2 _ _ _ _ _ Harg Hkv with "Hk"); first done.
      iIntros "Hk". read_jump. read_jump. wps_bind.
      iApply (wp_code_unit_from _ _ _ LongWidth _ _ _ _ _ Harg0 Harg1 Hi with "Hloan Hd Hj Hunit").
      iIntros (v Hv) "Hd Hj Hunit". iApply wps_return. by iFrame.
  Qed.

  Theorem wp_PyUnicode_READ api kv width base iv i c :
    val_to_Z kv i32 = Some (unit_kind width) -> val_to_Z iv i64 = Some i ->
    fntbl_entry api impl_PyUnicode_READ -∗ code_unit base width i c -∗
    WP unicode_fetch api kv base iv {{ v,
      ⌜val_to_Z v u32 = Some c⌝ ∗ code_unit base width i c }}.
  Proof.
    iIntros (Hkv Hi) "Hfn Hunit".
    iApply (wp_PyUnicode_READ_from _ _ _ _ _ _ _ _ Hkv Hi with "Hfn [] Hunit").
    iApply code_unit_loan.
  Qed.
End Fetch.
