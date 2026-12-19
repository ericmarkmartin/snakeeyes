From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch IntBranch.
From SnakeEyes.CPython Require Import ASCIIMask ByteLoop MemCompareAccess MemCompareScan.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* Specialize the shared comparator to the unsigned bytes read by
   memcmp. A one-byte value carries no alignment restriction. *)
Definition cmp_byte := cmp_element u8.
Definition cmp_before := cmp_less u8.
Definition memcmp_body := cmp_body u8.
Definition memcmp_blocks := cmp_unit_blocks u8.

Definition cmp_octet (x : byte) := [MByte x None].

Lemma cmp_octet_fits x : cmp_fits u8 cmp_octet byte_val x.
Proof.
  split; first done. have Hx := byte_in_range x.
  change (-2^31 ≤ byte_val x ≤ 2^31-1). lia.
Qed.

Lemma cmp_bytes_fits xs : Forall (cmp_fits u8 cmp_octet byte_val) xs.
Proof. apply Forall_forall. intros b _. apply cmp_octet_fits. Qed.

Lemma cmp_bytes_packed xs : flat_map cmp_octet xs = scan_bytes xs.
Proof. induction xs; first done. by rewrite /= IHxs. Qed.

Section Words.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wp_cmp_byte a k p iv i α x Φ :
    has_layout_loc a void* -> has_layout_loc k (it_layout u64) -> val_to_Z iv u64 = Some i ->
    a ↦ val_of_loc p -∗ k ↦ iv -∗ byte_address p i ↦{α} [MByte x None] -∗
    (∀ v, ⌜val_to_Z v i32 = Some (byte_val x)⌝ -∗
       a ↦ val_of_loc p -∗ k ↦ iv -∗ byte_address p i ↦{α} [MByte x None] -∗ Φ v) -∗
    WP cmp_byte (Val a) (Val k) {{ Φ }}.
  Proof.
    intros Ha Hk Hi. have [Hraw Hfit] := cmp_octet_fits x.
    iApply (wp_cmp_element u8 a k p iv i α _ _ Φ Ha Hk Hi ltac:(by apply has_layout_loc_1) Hraw Hfit).
  Qed.

  Lemma wps_cmp_before a b k p q iv i α β x y yes no Q Φ :
    has_layout_loc a void* -> has_layout_loc b void* ->
    has_layout_loc k (it_layout u64) -> val_to_Z iv u64 = Some i ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ k ↦ iv -∗
    byte_address p i ↦{α} [MByte x None] -∗ byte_address q i ↦{β} [MByte y None] -∗
    (a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ k ↦ iv -∗
     byte_address p i ↦{α} [MByte x None] -∗ byte_address q i ↦{β} [MByte y None] -∗
     WPs Goto (if byte_val x <? byte_val y then yes else no) {{ Q, Φ }}) -∗
    WPs cmp_before (Val a) (Val b) (Val k) yes no {{ Q, Φ }}.
  Proof.
    intros Ha Hb Hk Hi. have [Hu Hx] := cmp_octet_fits x. have [Hv Hy] := cmp_octet_fits y.
    iApply (wps_cmp_less u8 a b k p q iv i α β _ _ _ _ yes no Q Φ Ha Hb Hk Hi
      ltac:(by apply has_layout_loc_1) ltac:(by apply has_layout_loc_1) Hu Hx Hv Hy).
  Qed.
End Words.
