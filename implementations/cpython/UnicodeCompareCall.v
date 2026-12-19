From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell TruthOps UCS4Input
  UCS4Widen UnicodeCompareBlocks UnicodeCompareInit UnicodeCompareWords UnicodeCompareInline.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition uo_pass (wide : bool) d := if wide then uo_cast d else uo_deref d.
Definition uo_call e wide (f : var_name -> loc) :=
  Call (Val (uo_library e wide))
    [uo_pass wide (f "data1"); uo_pass wide (f "data2");
     UnOp (CastOp (IntOp u64)) (IntOp i64) (use{IntOp i64} (Val (f "len")))%E].

Section Call.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma uo_pass_read wide a d :
    ⊢ reads_ptr (pointer_word a d) (uo_pass wide a) d.
  Proof.
    destruct wide; last iApply read_cursor.
    iApply read_cast. iApply read_cursor.
  Qed.

  Lemma wp_uo_call e wide f d r α β s t Φ :
    length s = length t ->
    uo_native d (uo_width wide) s -> uo_native r (uo_width wide) t ->
    uo_service e wide -∗ uo_spans f d r (character_count s) -∗
    d ↦{α} native_units (uo_width wide) s -∗ r ↦{β} native_units (uo_width wide) t -∗
    (∀ v z, ⌜val_to_Z v i32 = Some z⌝ -∗ ⌜Z.sgn z = compare_text s t⌝ -∗
      uo_spans f d r (character_count s) -∗
      d ↦{α} native_units (uo_width wide) s -∗ r ↦{β} native_units (uo_width wide) t -∗ Φ v) -∗
    WP uo_call e wide f {{ Φ }}.
  Proof.
    iIntros (Hlen Hs Ht) "Hlib (Hd & Hr & Hn) Hs Ht Hnext".
    rewrite /uo_call. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (uo_pass_read with "Hd"). iIntros "Hd".
    iApply (uo_pass_read with "Hr"). iIntros "Hr".
    iApply wp_operand. iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    iApply (wp_integer_cast _ _ _ _ _ Hv).
    { have Hbound := val_to_Z_in_range _ _ _ Hv.
      change (-2^63 ≤ character_count s ≤ 2^63-1) in Hbound.
      change (0 ≤ character_count s ≤ 2^64-1). rewrite /character_count in Hbound |- *. lia. }
    iIntros (n Hn).
    iPoseProof (wp_uo_compare _ _ _ _ _ _ _ _ _ Hlen Hs Ht Hn with "Hlib Hs Ht") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (u) "(Hs & Ht & %z & %Hz)". destruct Hz as [Hu Hz].
    by iApply ("Hnext" with "[] [] [$Hd $Hr $Hn] Hs Ht").
  Qed.
End Call.
