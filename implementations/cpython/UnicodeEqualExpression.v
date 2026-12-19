From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import IntegerCell TruthOps UCS4Widen UnicodeJoinProbe UnicodeEqualEncoding.

Local Open Scope Z_scope.

Definition ue_ch (k : loc) := (use{IntOp u32} (Val k))%E.
Definition ue_literal n := UnOp (CastOp (IntOp u32)) (IntOp i32) (Val (i2v n i32)).

Definition ue_shift k n :=
  if decide (n = 0) then ue_ch k else
    BinOp ShrOp (IntOp u32) (IntOp u32) (ue_ch k) (ue_literal n).

Definition ue_expression k part :=
  match part with
  | UEPlain => ue_ch k
  | UELead tag n => BinOp OrOp (IntOp u32) (IntOp u32) (ue_literal tag) (ue_shift k n)
  | UETail n => BinOp OrOp (IntOp u32) (IntOp u32) (ue_literal 128)
      (BinOp AndOp (IntOp u32) (IntOp u32) (ue_shift k n) (ue_literal 63))
  end.

Section Expression.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Lemma read_ue_ch k c :
    ⊢ uj_value (integer_field k u32 c) (ue_ch k) u32 c.
  Proof. iIntros "!>" (Φ) "H Hnext". by iApply (wp_read_integer with "H Hnext"). Qed.

  Lemma read_ue_literal P n :
    0 ≤ n ≤ 65536 -> ⊢ uj_value P (ue_literal n) u32 n.
  Proof.
    intros Hn. iIntros "!>" (Φ) "HP Hnext".
    have H32 : n ∈ i32 by change (-2^31 ≤ n ≤ 2^31-1); lia.
    iApply (wp_integer_cast _ _ _ _ _ (val_to_of_Z _ _ _ _ (unit_encoded n _ H32))).
    { change (0 ≤ n ≤ 2^32-1). lia. }
    iIntros (v Hv). by iApply ("Hnext" with "[] HP").
  Qed.

  Lemma read_ue_binary P op a b n m r :
    int_arithop_result u32 n m op = Some r -> int_arithop_sidecond u32 n m r op ->
    uj_value P a u32 n -∗ uj_value P b u32 m -∗
    uj_value P (BinOp op (IntOp u32) (IntOp u32) a b) u32 r.
  Proof.
    intros Hresult Hside. iIntros "#Ha #Hb !>" (Φ) "HP Hnext".
    iApply wp_left_operand. iApply ("Ha" with "HP"). iIntros (v Hv) "HP".
    iApply wp_right_operand. iApply ("Hb" with "HP"). iIntros (w Hw) "HP".
    iApply (wp_int_arithop _ _ _ _ _ _ _ _ Hv Hw Hresult Hside).
    iIntros (u Hu). iNext. iApply ("Hnext" with "[] HP"). iPureIntro. by eapply val_to_of_Z.
  Qed.

  Lemma read_ue_shift k c n :
    0 ≤ c -> 0 ≤ n < 32 ->
    ⊢ uj_value (integer_field k u32 c) (ue_shift k n) u32 (c ≫ n).
  Proof.
    intros Hc Hn. rewrite /ue_shift. destruct (decide (n = 0)) as [->|].
    - rewrite Z.shiftr_0_r. by iApply read_ue_ch.
    - iApply (read_ue_binary _ _ _ _ c n with "[] []").
      + done.
      + split; done.
      + iApply read_ue_ch.
      + iApply read_ue_literal. lia.
  Qed.

  Lemma read_ue_expression k c part :
    0 ≤ c -> ue_valid_part part ->
    ⊢ uj_value (integer_field k u32 c) (ue_expression k part) u32 (ue_octet c part).
  Proof.
    intros Hc Hpart. destruct part as [|tag n|n]; first iApply read_ue_ch.
    - destruct Hpart as [Htag Hshift].
      iApply (read_ue_binary _ _ _ _ tag (c ≫ n) with "[] []"); [done|done| |].
      + iApply read_ue_literal. lia.
      + by iApply read_ue_shift.
    - iApply (read_ue_binary _ _ _ _ 128 (Z.land (c ≫ n) 63) with "[] []"); [done|done| |].
      + iApply read_ue_literal. lia.
      + iApply (read_ue_binary _ _ _ _ (c ≫ n) 63 with "[] []"); [done|done| |].
        * by iApply read_ue_shift.
        * iApply read_ue_literal. lia.
  Qed.
End Expression.
