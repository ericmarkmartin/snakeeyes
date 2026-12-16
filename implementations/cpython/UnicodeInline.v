From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import UnicodeDataCode UnicodeState UnicodeFlags.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition inline_layout (ascii : bool) :=
  if ascii then layout_of struct_unicode_ascii else layout_of struct_unicode_compact.

Definition inline_data p ascii := p offset{inline_layout ascii}ₗ 1.

Lemma inline_address p ascii :
  inline_data p ascii = p +ₗ (if ascii then 40 else 56).
Proof. by destruct ascii. Qed.

Definition inline_expr (a : loc) ascii :=
  UnOp (CastOp PtrOp) PtrOp
    ((UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a)))
      at_offset{inline_layout ascii, PtrOp, IntOp i32} (i2v 1 i32))%E.

Ltac data_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Inline.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_unicode_flag a api p R b yes no join Q Φ :
    has_layout_loc a void* ->
    a ↦ val_of_loc p -∗
    WP call_ptr api p {{ v, ⌜val_to_Z v u32 = Some (bool_to_Z b)⌝ ∗ R }} -∗
    (a ↦ val_of_loc p -∗ R -∗ WPs (if b then yes else no) {{ Q, Φ }}) -∗
    WPs (if{IntOp u32, join}: Call (Val api) [UnOp (CastOp PtrOp) PtrOp
      (use{PtrOp} (Val a))%E] then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Ha) "Ha Hcall Hnext". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv HR]".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). destruct b; by iApply ("Hnext" with "Ha HR").
  Qed.

  Lemma wp_inline_data a p ascii Φ :
    has_layout_loc a void* ->
    a ↦ val_of_loc p -∗ loc_in_bounds (inline_data p ascii) 0 -∗
    (a ↦|void*| -∗ Φ (val_of_loc (inline_data p ascii))) -∗
    WP inline_expr a ascii {{ Φ }}.
  Proof.
    iIntros (Ha) "Ha #Hbound Hnext". rewrite /inline_expr.
    iApply wp_operand. iApply wp_right_operand. iApply wp_operand.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply (wp_ptr_offset _ _ p _ _ 1 with "Hbound"); [apply val_to_of_loc|done|]. iNext.
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iApply "Hnext". by iApply (forget_pointer with "Ha").
  Qed.

  (* The compact record ends at the start of the payload. The offset
     depends on the ASCII flag, even for a one-byte character kind. *)
  Theorem wp_compact_data_from api test p n ascii (P : iProp Σ) :
    flag_bit n 6 = bool_to_Z ascii ->
    state_access p n P -∗
    fntbl_entry api (impl__PyUnicode_COMPACT_DATA test) -∗
    fntbl_entry test impl_snakeeyes_unicode_ascii -∗ P -∗
    loc_in_bounds (inline_data p ascii) 0 -∗
    WP call_ptr api p {{ v, ⌜v = val_of_loc (inline_data p ascii)⌝ ∗ P }}.
  Proof.
    iIntros (Hflag) "#Hloan #Hfn #Htest Hstate #Hbound".
    iApply (wp_pointer_blocks "op" with "Hfn"); [done|done|done|].
    iIntros (a Ha) "Ha". data_jump.
    iPoseProof (wp_snakeeyes_unicode_ascii_from with "Hloan Htest Hstate") as "Hcall". rewrite Hflag.
    iApply (wps_unicode_flag _ _ _ _ _ _ _ _ _ _ Ha with "Ha Hcall"). iIntros "Ha Hstate".
    destruct ascii.
    - data_jump. wps_bind. iApply (wp_inline_data _ _ true _ Ha with "Ha Hbound").
      iIntros "Ha". iApply wps_return. by iFrame.
    - data_jump. data_jump. wps_bind. iApply (wp_inline_data _ _ false _ Ha with "Ha Hbound").
      iIntros "Ha". iApply wps_return. by iFrame.
  Qed.

  Theorem wp_compact_data api test p n ascii :
    flag_bit n 6 = bool_to_Z ascii ->
    fntbl_entry api (impl__PyUnicode_COMPACT_DATA test) -∗
    fntbl_entry test impl_snakeeyes_unicode_ascii -∗ state_byte p n -∗
    loc_in_bounds (inline_data p ascii) 0 -∗
    WP call_ptr api p {{ v, ⌜v = val_of_loc (inline_data p ascii)⌝ ∗ state_byte p n }}.
  Proof.
    iIntros (Hflag) "Hfn Htest Hstate Hb".
    iApply (wp_compact_data_from _ _ _ _ _ _ Hflag
      with "[] Hfn Htest Hstate Hb"). iApply state_access_byte.
  Qed.
End Inline.
