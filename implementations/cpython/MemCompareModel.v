From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch IntBranch.
From SnakeEyes.CPython Require Import ASCIIMask ByteLoop TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

(* A library model. Compare the first differing unsigned characters
   and stop as soon as their order is known. Reading both spans
   requires only fractional permissions, including when they alias. *)
Definition cmp_byte (p i : expr) :=
  UnOp (CastOp (IntOp i32)) (IntOp u8) (use{IntOp u8} (byte_at p i))%E.
Definition cmp_before (p q i : expr) yes no :=
  (if{IntOp i32, None}: cmp_byte p i <{IntOp i32,IntOp i32,i32} cmp_byte q i
    then Goto yes else Goto no)%E.

Definition memcmp_body : function := {|
  f_args := [("a", void*); ("b", void*); ("n", it_layout u64)];
  f_local_vars := [("i", it_layout u64)];
  f_init := "init";
  f_code := (
    <[ "init" := "i" <-{IntOp u64} (i2v 0 u64); Goto "check" ]> $
    <[ "check" :=
      if{IntOp i32, None}: (use{IntOp u64} "i") <{IntOp u64,IntOp u64,i32} (use{IntOp u64} "n")
      then Goto "left" else Goto "equal" ]> $
    <[ "left" := cmp_before "a" "b" "i" "less" "right" ]> $
    <[ "right" := cmp_before "b" "a" "i" "more" "next" ]> $
    <[ "next" := "i" <-{IntOp u64} (use{IntOp u64} "i") +{IntOp u64,IntOp u64} (i2v 1 u64);
      Goto "check" ]> $
    <[ "less" := Return (i2v (-1) i32) ]> $
    <[ "more" := Return (i2v 1 i32) ]> $
    <[ "equal" := Return (i2v 0 i32) ]> $∅)%E
|}.

Definition memcmp_blocks (a b l k : loc) :=
  subst_stmt [("a", val_of_loc a); ("b", val_of_loc b);
    ("n", val_of_loc l); ("i", val_of_loc k)] <$> f_code memcmp_body.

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
    iIntros (Ha Hk Hi) "Ha Hk Hx Hnext".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hx") as "#Hb".
    rewrite /cmp_byte. iApply wp_operand. wp_bind.
    iApply (wp_byte_at _ _ _ _ _ _ Ha Hk Hi with "Hb Ha Hk"). iIntros "Ha Hk".
    iApply (wp_deref with "Hx"); [by right|apply val_to_of_loc|by apply has_layout_loc_1|done|].
    iNext. iIntros (st) "Hx".
    have Hx : val_to_Z [MByte x None] u8 = Some (byte_val x) by done.
    rewrite (mem_cast_id_int _ _ _ Hx). iApply (wp_integer_cast _ _ _ _ _ Hx).
    { have Hrange := byte_in_range x. change (-2^31 ≤ byte_val x ≤ 2^31-1). lia. }
    iIntros (v Hv). by iApply ("Hnext" with "[] Ha Hk Hx").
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
    iIntros (Ha Hb Hk Hi) "Ha Hb Hk Hx Hy Hnext". rewrite /cmp_before.
    wps_bind. iApply wp_left_operand.
    iApply (wp_cmp_byte _ _ _ _ _ _ _ _ Ha Hk Hi with "Ha Hk Hx"). iIntros (v Hv) "Ha Hk Hx".
    iApply wp_right_operand.
    iApply (wp_cmp_byte _ _ _ _ _ _ _ _ Hb Hk Hi with "Hb Hk Hy"). iIntros (w Hw) "Hb Hk Hy".
    iApply (wp_int_lt _ _ _ _ _ _ Hv Hw). iNext.
    destruct (Z.ltb_spec (byte_val x) (byte_val y)).
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      by iApply ("Hnext" with "Ha Hb Hk Hx Hy").
    - rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply ("Hnext" with "Ha Hb Hk Hx Hy").
  Qed.
End Words.
