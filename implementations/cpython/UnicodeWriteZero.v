From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeWriteCode UnicodeUnit UnicodeRecord UnicodeWriteUnit.

Local Open Scope Z_scope.

Section Zero.
  Context `{!refinedcG Σ}.

  (* Resizing writes a literal zero after the last character.
     The exact bytes matter when this trailer is later copied. *)
  Lemma wp_PyUnicode_WRITE_zero api kv base iv width i :
    val_to_Z kv i32 = Some (unit_kind width) -> val_to_Z iv i64 = Some i ->
    fntbl_entry api impl_PyUnicode_WRITE -∗
    unit_address base width i ↦|it_layout (unit_type width)| -∗
    WP unicode_store api kv base iv (i2v 0 u32) {{ _,
      canonical_zero (unit_address base width i) width }}.
  Proof.
    intros Hk Hi. apply (wp_PyUnicode_WRITE_value _ _ _ _ _ _ _ 0 _ Hk Hi);
      by destruct width.
  Qed.
End Zero.
