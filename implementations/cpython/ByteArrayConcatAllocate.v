From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch Indexed.
From SnakeEyes.CPython Require Import ReserveCells UnicodeAllocation UnicodeNew
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatRelease ByteArrayConcatDone
  ByteArrayConcatTest ByteArrayConcatOutput ByteArrayConcatSum.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ) (n m : nat).

  Definition ac_space e s n m Φ v :=
    unicode_space (ac_done e s (Φ v))
      (λ p, ac_ready token e s p n m (Φ (val_of_loc p))) v.

  Definition ac_request e s n m Φ :=
    (∀ v, ⌜val_to_Z v i64 = Some (Z.of_nat (n + m))⌝ -∗
      ac_length (ac_va s) (Z.of_nat n) -∗ ac_length (ac_vb s) (Z.of_nat m) -∗
      WP call_index (ac_from e) NULL_loc v {{ ac_space e s n m Φ }})%I.

  Lemma wps_ac_space e s n m Φ v :
    ac_args s -∗ ac_result s ↦|void*| -∗ ac_space e s n m Φ v -∗
    WPs (Val (ac_result s) <-{PtrOp} Val v;
      if{IntOp i32, Some "#3"}: ac_test (ac_result s) then Goto "#10" else Goto "#11")
      {{ ac_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros "Hargs Hd [[%Hv Hdone]|(%p & [-> %Hp] & _ & Hready)]".
    - iApply (wps_ac_missing _ _ _ _ _ _ _ Hv with "Hd"). iIntros (Hd) "Hd".
      ac_jump. ac_jump. iApply (wps_ac_done with "[Hargs Hd] Hdone").
      iDestruct "Hargs" as "[Ha Hb]". rewrite /ac_locals. iFrame.
      iPureIntro. split; first done. by rewrite Hv.
    - by iApply (wps_ac_ready _ _ _ _ _ _ _ Hp with "Hargs Hd Hready").
  Qed.

  Definition ac_new e s := UnOp (CastOp PtrOp) PtrOp
    (Call (Val (ac_from e)) [Val NULL_loc; ac_plus (ac_va s) (ac_vb s)]).

  Lemma wp_ac_new e s n m Φ :
    Z.of_nat (n + m) ≤ max_int i64 ->
    ac_length (ac_va s) (Z.of_nat n) -∗ ac_length (ac_vb s) (Z.of_nat m) -∗
    ac_request e s n m Φ -∗ WP ac_new e s {{ ac_space e s n m Φ }}.
  Proof.
    iIntros (Hbound) "Hleft Hright Hrequest". rewrite /ac_new.
    iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl. iApply @wp_value.
    iApply (wp_ac_plus _ _ _ _ _ Hbound with "Hleft Hright"). iIntros (v Hv) "Hleft Hright".
    iSpecialize ("Hrequest" $! v with "[] Hleft Hright"); first done.
    iApply (wp_wand with "Hrequest"). iIntros (r) "Hspace".
    iApply (wp_cast_space with "Hspace"). by iIntros "$".
  Qed.

  Lemma wps_ac_allocate e s n m Φ :
    Z.of_nat (n + m) ≤ max_int i64 ->
    ac_args s -∗ ac_result s ↦|void*| -∗
    ac_length (ac_va s) (Z.of_nat n) -∗ ac_length (ac_vb s) (Z.of_nat m) -∗
    ac_request e s n m Φ -∗
    WPs Goto "#2" {{ ac_blocks e s, ac_post s Φ }}.
  Proof.
    iIntros (Hbound) "Hargs Hd Hleft Hright Hrequest".
    iPoseProof (wp_ac_new _ _ _ _ _ Hbound with "Hleft Hright Hrequest") as "Hnew".
    ac_jump. wps_bind. iApply (wp_wand with "Hnew"). iIntros (r) "Hspace".
    by iApply (wps_ac_space with "Hargs Hd Hspace").
  Qed.
End Allocate.
