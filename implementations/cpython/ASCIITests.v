From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIMemory ASCIIOperands.

Local Open Scope Z_scope.

Definition scan_mask_expr (slot : loc) :=
  BinOp AndOp (IntOp u64) (IntOp u64)
    (use{IntOp u64} (Val slot))%E (i2v 9259542123273814144 u64).

Section Tests.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (Φ : val -> iProp Σ).

  Lemma wps_scan_test R a p b join yes no Q Φ :
    has_layout_loc a void* ->
    a ↦ val_of_loc p -∗ scan_view R p [b] -∗ R -∗
    (a ↦ val_of_loc p -∗ R -∗
      WPs (if decide (byte_val b < 128) then no else yes) {{ Q, Φ }}) -∗
    WPs (if{IntOp i32, join}: (scan_test a) then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Ha) "Ha #Hview HR Hnext". wps_bind.
    iApply (wp_scan_test _ _ _ _ _ Ha with "Ha Hview HR"). iIntros (v Hv) "Ha HR".
    iApply (wps_if _ _ _ _ _ _ _ _ Hv). rewrite byte_mask.
    destruct (decide (byte_val b < 128)); by iApply ("Hnext" with "Ha HR").
  Qed.

  Lemma wps_scan_word_at q R a slot p bs join yes no Q Φ :
    has_layout_loc a void* -> word_aligned p -> length bs = 8%nat ->
    a ↦ val_of_loc p -∗ slot ↦|it_layout u64| -∗ scan_view_at q R p bs -∗ R -∗
    (⌜has_layout_loc slot (it_layout u64)⌝ -∗
      a ↦ val_of_loc p -∗ slot ↦ scan_bytes bs -∗ R -∗
      WPs (if decide (Forall (λ b, byte_val b < 128) bs) then no else yes) {{ Q, Φ }}) -∗
    WPs (Val slot <-{IntOp u64} (scan_read_word a);
      if{IntOp u64, join}: (scan_mask_expr slot) then yes else no) {{ Q, Φ }}.
  Proof.
    iIntros (Ha Hp Hlen) "Ha Hslot #Hview HR Hnext". wps_bind.
    iApply (wp_scan_read_word_at _ _ _ _ _ _ Ha Hp Hlen with "Ha Hview HR"). iIntros "Ha HR".
    have Hval := load_octets bs Hlen.
    iApply (wps_store _ _ _ (IntOp u64) with "Hslot"); first exact (val_to_Z_length _ _ _ Hval).
    iIntros (Hslot) "Hslot". wps_bind. rewrite /scan_mask_expr. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hslot Hval with "Hslot"). iIntros "Hslot".
    iApply (wp_int_arithop _ _ _ _ (octet_word bs) 9259542123273814144
      (Z.land (octet_word bs) 9259542123273814144)); [done|done|done|done|].
    iIntros (v Hv). iNext.
    iApply (wps_if _ _ _ _ _ _ _ _ (val_to_of_Z _ _ _ _ Hv)).
    destruct (decide (Forall (λ b, byte_val b < 128) bs)) as [Hall|Hbad].
    - rewrite (proj2 (scan_mask bs Hlen) Hall). by iApply ("Hnext" with "[] Ha Hslot HR").
    - rewrite bool_decide_true.
      + by iApply ("Hnext" with "[] Ha Hslot HR").
      + by intros H; apply Hbad, (proj1 (scan_mask bs Hlen)).
  Qed.

  Lemma wps_scan_word R a slot p bs join yes no Q Φ :
    has_layout_loc a void* -> word_aligned p -> length bs = 8%nat ->
    a ↦ val_of_loc p -∗ slot ↦|it_layout u64| -∗ scan_view R p bs -∗ R -∗
    (⌜has_layout_loc slot (it_layout u64)⌝ -∗
      a ↦ val_of_loc p -∗ slot ↦ scan_bytes bs -∗ R -∗
      WPs (if decide (Forall (λ b, byte_val b < 128) bs) then no else yes) {{ Q, Φ }}) -∗
    WPs (Val slot <-{IntOp u64} (scan_read_word a);
      if{IntOp u64, join}: (scan_mask_expr slot) then yes else no) {{ Q, Φ }}.
  Proof. exact (wps_scan_word_at 1%Qp R a slot p bs join yes no Q Φ). Qed.
End Tests.
