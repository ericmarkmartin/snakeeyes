From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Forward Stack Branch.
From SnakeEyes.CPython Require Import UnicodeWriteCode UnicodeUnit UnicodeFetch
  UnicodeStore IntegerCell ArgumentFrame TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition unicode_store (api : loc) (kv : val) (base : loc) (iv cv : val) :=
  Call (Val api) [Val kv; Val base; Val iv; Val cv].

Section Unit.
  Context `{!refinedcG Σ}.

  (* The inline primitive has no bounds check. Its caller supplies the
     exact writable unit, as well as a code point fitting the width. *)
  Theorem wp_PyUnicode_WRITE api kv base iv cv width i ch :
    val_to_Z kv i32 = Some (unit_kind width) -> val_to_Z iv i64 = Some i ->
    val_to_Z cv u32 = Some ch -> ch ∈ unit_type width ->
    fntbl_entry api impl_PyUnicode_WRITE -∗
    unit_address base width i ↦|it_layout (unit_type width)| -∗
    WP unicode_store api kv base iv cv {{ _,
      integer_field (unit_address base width i) (unit_type width) ch }}.
  Proof.
    iIntros (Hk Hi Hc Hfits) "#Hfn Hcell".
    iApply (wp_argument_frame [("kind", IntOp i32); ("data", PtrOp); ("index", IntOp i64);
      ("value", IntOp u32)] _ api [kv; val_of_loc base; iv; cv] with "Hfn");
      [done|done|check_arguments|].
    enter_arguments. iDestruct "Hargs" as "(Hk & Hd & Hj & Hc & _)".
    read_jump. iApply (wps_kind_eq _ _ _ 1 _ _ _ _ _ Harg Hk with "Hk"); first done.
    iIntros "Hk". destruct width.
    - read_jump. wps_bind. iApply wp_operand.
      iApply (wp_int_local _ _ _ _ _ Harg2 Hc with "Hc"). iIntros "Hc".
      iApply (wp_integer_cast _ _ _ _ _ Hc Hfits). iIntros (v Hv).
      iApply (wps_store_unit ByteWidth _ _ _ _ _ _ _ _ _ _ Harg0 Harg1 Hi Hv with "Hd Hj Hcell").
      iIntros "Hd Hj Hcell". iApply wps_return. by iFrame.
    - read_jump. iApply (wps_kind_eq _ _ _ 2 _ _ _ _ _ Harg Hk with "Hk"); first done.
      iIntros "Hk". read_jump. wps_bind. iApply wp_operand.
      iApply (wp_int_local _ _ _ _ _ Harg2 Hc with "Hc"). iIntros "Hc".
      iApply (wp_integer_cast _ _ _ _ _ Hc Hfits). iIntros (v Hv).
      iApply (wps_store_unit ShortWidth _ _ _ _ _ _ _ _ _ _ Harg0 Harg1 Hi Hv with "Hd Hj Hcell").
      iIntros "Hd Hj Hcell". iApply wps_return. by iFrame.
    - read_jump. iApply (wps_kind_eq _ _ _ 2 _ _ _ _ _ Harg Hk with "Hk"); first done.
      iIntros "Hk". read_jump. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Harg2 Hc with "Hc"). iIntros "Hc".
      iApply (wps_store_unit LongWidth _ _ _ _ _ _ _ _ _ _ Harg0 Harg1 Hi Hc with "Hd Hj Hcell").
      iIntros "Hd Hj Hcell". iApply wps_return. by iFrame.
  Qed.
End Unit.
