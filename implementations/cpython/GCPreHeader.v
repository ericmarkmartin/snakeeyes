From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import TruthOps SequenceCheck ReferenceWrappers GCNewCode GCType.

Local Open Scope string_scope.

Definition signed_bit n :=
  BinOp ShlOp (IntOp i32) (IntOp i32) (Val (i2v 1 i32)) (Val (i2v n i32)).
Definition managed_bits :=
  UnOp (CastOp (IntOp u64)) (IntOp i32)
    (BinOp OrOp (IntOp i32) (IntOp i32) (signed_bit 3) (signed_bit 4)).
Definition inline_bit := UnOp (CastOp (IntOp u64)) (IntOp i32) (signed_bit 2).

Section PreHeader.
  Context `{!refinedcG Σ}.

  Lemma wp_gc_mask : ⊢ WP feature_bit_expr 14 {{ v, ⌜val_to_Z v u64 = Some 16384⌝ }}.
  Proof.
    rewrite /feature_bit_expr. iApply wp_right_operand.
    iApply (wp_cast_int _ _ (i2v 14 u64) 14); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ 1 14 16384); [done|done|done|done|].
    iIntros (v Hv). iNext. iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma wp_managed_mask : ⊢ WP managed_bits {{ v, ⌜val_to_Z v u64 = Some 24⌝ }}.
  Proof.
    rewrite /managed_bits /signed_bit. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_int_arithop _ _ _ _ 1 3 8); [done|done|done|done|].
    iIntros (u Hu). iNext. iApply wp_right_operand.
    iApply (wp_int_arithop _ _ _ _ 1 4 16); [done|done|done|done|].
    iIntros (v Hv). iNext.
    iApply (wp_int_arithop _ _ _ _ 8 16 24); [by eapply val_to_of_Z|by eapply val_to_of_Z|done|done|].
    iIntros (r Hr). iNext.
    iApply (wp_integer_cast _ _ 24); [by eapply val_to_of_Z|done|].
    by iIntros (z Hz).
  Qed.

  Lemma wp_inline_mask : ⊢ WP inline_bit {{ v, ⌜val_to_Z v u64 = Some 4⌝ }}.
  Proof.
    rewrite /inline_bit /signed_bit. iApply wp_operand.
    iApply (wp_int_arithop _ _ _ _ 1 2 4); [done|done|done|done|].
    iIntros (r Hr). iNext. iApply (wp_integer_cast _ _ 4); [by eapply val_to_of_Z|done|].
    by iIntros (z Hz).
  Qed.

  Local Open Scope Z_scope.

  Definition preheader_size flags : Z :=
    bool_to_Z (feature flags 16384) * 16 + (bool_to_Z (feature flags 24) * 2) * 8.

  (* Cover all four combinations of GC and managed-field bits. *)
  Lemma wp__PyType_PreHeaderSize api test t flags :
    fntbl_entry api (impl__PyType_PreHeaderSize test) -∗
    fntbl_entry test impl__PyType_HasFeature -∗ collector_flags t flags -∗
    WP call_ptr api t {{ v, ⌜val_to_Z v u64 = Some (preheader_size flags)⌝ ∗ collector_flags t flags }}.
  Proof.
    iIntros "Hapi #Htest Hflags".
    iApply (wp_reference_frame _ _ "tp" _ t with "Hapi"); try done; first apply val_to_of_loc.
    iIntros (a Ha) "Ha". iApply wps_goto; first by rewrite /reference_blocks lookup_fmap /=.
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_operand. iApply wp_left_operand. iApply wp_left_operand. iApply wp_operand.
    iApply (wp_gc_test test a t flags (feature_bit_expr 14) 16384 _ Ha
      with "Htest Ha Hflags []"); first iApply wp_gc_mask.
    iIntros (u Hu) "Ha Hflags".
    set g := bool_to_Z (feature flags 16384).
    set m := bool_to_Z (feature flags 24).
    iApply (wp_integer_cast _ _ g); [done|by rewrite /g; destruct (feature flags 16384)|].
    iIntros (v Hv).
    iApply (wp_int_arithop _ _ _ _ g 16 (g * 16)); [done|done|done|by rewrite /g; destruct (feature flags 16384)|].
    iIntros (first Hfirst). iNext.
    iApply wp_right_operand. iApply wp_left_operand. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_gc_test test a t flags managed_bits 24 _ Ha
      with "Htest Ha Hflags []"); first iApply wp_managed_mask.
    iIntros (r Hr) "Ha Hflags".
    iApply (wp_int_arithop _ _ _ _ m 2 (m * 2)); [done|done|done|by rewrite /m; destruct (feature flags 24)|].
    iIntros (z Hz). iNext. iApply (wp_integer_cast _ _ (m * 2));
      [by eapply val_to_of_Z|by rewrite /m; destruct (feature flags 24)|].
    iIntros (n Hn).
    iApply (wp_int_arithop _ _ _ _ (m * 2) 8 (m * 2 * 8)); [done|done|done|by rewrite /m; destruct (feature flags 24)|].
    iIntros (second Hsecond). iNext.
    iApply (wp_int_arithop _ _ _ _ (g * 16) (m * 2 * 8) (preheader_size flags));
      [by eapply val_to_of_Z|by eapply val_to_of_Z|done| |].
    { by rewrite /preheader_size; destruct (feature flags 16384), (feature flags 24). }
    iIntros (s Hs). iNext. iApply (wp_integer_cast _ _ (preheader_size flags));
      [by eapply val_to_of_Z|by eapply val_of_Z_in_range|].
    iIntros (out Hout). iApply wps_return.
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha". by iFrame.
  Qed.

  Lemma plain_preheader flags : plain_gc_flags flags -> preheader_size flags = 16%Z.
  Proof. intros (Hgc & Hmanaged & _). by rewrite /preheader_size Hgc Hmanaged. Qed.
End PreHeader.
