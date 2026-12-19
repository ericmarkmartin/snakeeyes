From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ASCIIMask MemCompare ByteLoop MemCompareScan MemCompareModel.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma cmp_cons x y xs ys :
  byte_order (x :: xs) (y :: ys) =
    if byte_val x <? byte_val y then -1 else
    if byte_val y <? byte_val x then 1 else byte_order xs ys.
Proof. done. Qed.

Lemma cmp_range xs ys : byte_order xs ys = -1 ∨ byte_order xs ys = 0 ∨ byte_order xs ys = 1.
Proof.
  induction xs as [|x xs IH] in ys |- *; destruct ys as [|y ys];
    [by right; left|by left|by right; right|].
  rewrite cmp_cons. destruct (byte_val x <? byte_val y); first by left.
  destruct (byte_val y <? byte_val x); first by right; right. by apply IH.
Qed.

Section Loop.
  Context `{!refinedcG Σ}.

  Lemma cmp_span_cons p i α x xs :
    byte_address p i ↦{α} scan_bytes (x :: xs) ⊣⊢
    byte_address p i ↦{α} [MByte x None] ∗ byte_address p (i+1) ↦{α} scan_bytes xs.
  Proof. by rewrite /scan_bytes fmap_cons heap_mapsto_cons byte_address_step. Qed.

  (* The suffix still contains exactly n-i bytes. No address in the
     compared buffers is computed when the suffix is empty. *)
  Lemma wps_memcmp_loop a b l k p q nv n α β xs ys iv i (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    has_layout_loc l (it_layout u64) -> has_layout_loc k (it_layout u64) ->
    val_to_Z nv u64 = Some n -> val_to_Z iv u64 = Some i ->
    length xs = length ys -> i + Z.of_nat (length xs) = n ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ l ↦ nv -∗ k ↦ iv -∗
    byte_address p i ↦{α} scan_bytes xs -∗ byte_address q i ↦{β} scan_bytes ys -∗
    (a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ l ↦ nv -∗ k ↦|it_layout u64| -∗
      byte_address p i ↦{α} scan_bytes xs -∗ byte_address q i ↦{β} scan_bytes ys -∗
      Φ (i2v (byte_order xs ys) i32)) -∗
    WPs Goto "check" {{ memcmp_blocks a b l k, Φ }}.
  Proof.
    intros Ha Hb Hl Hk Hn Hi Hlen Htotal.
    rewrite -!cmp_bytes_packed.
    iApply (wps_compare_elements u8 cmp_octet byte_val a b l k p q nv n α β xs ys iv i Φ
      Ha Hb Hl Hk ltac:(by apply has_layout_loc_1) ltac:(by apply has_layout_loc_1)
      (cmp_bytes_fits xs) (cmp_bytes_fits ys) Hn Hi Hlen Htotal).
  Qed.
End Loop.
