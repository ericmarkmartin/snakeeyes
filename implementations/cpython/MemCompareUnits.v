From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import ByteFrame ByteLoop MemCompareAccess MemCompareScan
  MemCompare UnicodeOrder.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Entry.
  Context `{!refinedcG Σ}.
  Context {A : Type}.

  (* Read exactly two equal-length arrays. The element representation
     determines the stride and signedness, independently of the common
     size_t loop index. A zero count dereferences neither input. *)
  Theorem wp_compare_elements api it (encode : A -> val) (decode : A -> Z)
      p q nv α β xs ys :
    has_layout_loc p (it_layout it) -> has_layout_loc q (it_layout it) ->
    Forall (cmp_fits it encode decode) xs -> Forall (cmp_fits it encode decode) ys ->
    length xs = length ys -> val_to_Z nv u64 = Some (Z.of_nat (length xs)) ->
    fntbl_entry api (cmp_body it) -∗
    p ↦{α} flat_map encode xs -∗ q ↦{β} flat_map encode ys -∗
    WP mem_compare_call api p q nv {{ v,
      p ↦{α} flat_map encode xs ∗ q ↦{β} flat_map encode ys ∗
      ∃ z, ⌜val_to_Z v i32 = Some z ∧ Z.sgn z = compare_text (decode <$> xs) (decode <$> ys)⌝ }}.
  Proof.
    iIntros (Hp Hq Hxs Hys Hlen Hn) "Hentry Hx Hy".
    iApply (wp_byte_frame (cmp_body it) api "a" "b" "n" "i" void* p (val_of_loc q) nv
      (Z.of_nat (length xs)) _ with "Hentry"); [done|done|apply val_of_loc_n_length|done|].
    iIntros (a b l k Ha Hb Hl) "Ha Hb Hl Hk".
    copy_jump. iApply (wps_store _ _ _ (IntOp u64) with "Hk"); first done.
    iIntros (Hk) "Hk".
    iApply (wps_compare_elements it encode decode a b l k p q nv _ α β xs ys (i2v 0 u64) 0 _
      Ha Hb Hl Hk Hp Hq Hxs Hys Hn ltac:(done) Hlen ltac:(lia)
      with "Ha Hb Hl Hk [Hx] [Hy]").
    - by rewrite /cmp_address offset_loc_0.
    - by rewrite /cmp_address offset_loc_0.
    - iIntros "Ha Hb Hl Hk Hx Hy". rewrite /cmp_address !offset_loc_0. iFrame.
      iExists (compare_text (decode <$> xs) (decode <$> ys)). iPureIntro.
      rewrite -(uo_sign (decode <$> xs) (decode <$> ys)).
      by destruct (compare_text (decode <$> xs) (decode <$> ys)).
  Qed.
End Entry.
