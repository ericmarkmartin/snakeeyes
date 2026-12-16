From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen Probe
  ByteArrayConcatLength BytesConcatGuard.

Local Open Scope Z_scope.

Definition bc_empty e d (a : loc) :=
  LogicalAnd (IntOp i32) (IntOp i32) i32
    (BinOp (EqOp i32) (IntOp i64) (IntOp i64) (ac_read d)
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32)))
    (bc_exact e (use{PtrOp} (Val a))%E).

Section Empty.
  Context `{!refinedcG Σ}.
  Implicit Types (yes no : iProp Σ) (n : nat).

  (* The type test refers to the other operand and is skipped entirely
     when this descriptor has nonzero length. *)
  Definition bc_empty_test e d x yes no :=
    (∃ n R exact, ac_length d (Z.of_nat n) ∗ R ∗
      (□ (⌜n = O⌝ -∗ bc_exact_read e x R exact)) ∗
      (ac_length d (Z.of_nat n) -∗ R -∗
        if bool_decide (n = O) && exact then yes else no))%I.

  Lemma read_bc_empty e d a x n R exact :
    (□ (⌜n = O⌝ -∗ bc_exact_read e x R exact)) -∗
    reads_flag (ac_length d (Z.of_nat n) ∗ pointer_word a x ∗ R)
      (bc_empty e d a) (bool_decide (n = O) && exact).
  Proof.
    iIntros "#Htype". iApply flag_and.
    - iIntros "!>" (Φ) "[Hlen Hrest] Hnext".
      iApply wp_left_operand. iApply (wp_ac_length with "Hlen"). iIntros (v Hv) "Hlen".
      iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
      iApply (wp_int_eq _ _ _ (Z.of_nat n) 0); [done|done|]. iNext.
      iApply ("Hnext" with "[] [$Hlen $Hrest]"). iPureIntro.
      rewrite i2v_bool_Some. repeat case_bool_decide; try done; lia.
    - iIntros "!>" (Hn). apply bool_decide_eq_true_1 in Hn.
      iPoseProof ("Htype" with "[]") as "#Htype'"; first done.
      iPoseProof (read_cursor a x) as "#Hread".
      iPoseProof (read_bc_exact with "Hread Htype'") as "#Hcheck".
      iApply (flag_access with "[] Hcheck").
      iIntros "!> [Hlen $] Hrest". by iFrame.
  Qed.

  Lemma wp_bc_empty e d a x yes no (Φ : val -> iProp Σ) :
    pointer_word a x -∗ bc_empty_test e d x yes no -∗
    (∀ (keep : bool) v, ⌜val_to_Z v i32 = Some (bool_to_Z keep)⌝ -∗ pointer_word a x -∗ (if keep then yes else no) -∗
      Φ v) -∗ WP bc_empty e d a {{ Φ }}.
  Proof.
    iIntros "Ha (%n & %R & %exact & Hlen & HR & Htype & Hchoice) Hnext".
    iPoseProof (read_bc_empty _ _ a with "Htype") as "#Hread".
    iApply ("Hread" with "[$Ha $Hlen $HR]"). iIntros (v Hv) "(Hlen & Ha & HR)".
    by iApply ("Hnext" $! (bool_decide (n = O) && exact) with "[] Ha (Hchoice Hlen HR)").
  Qed.
End Empty.
