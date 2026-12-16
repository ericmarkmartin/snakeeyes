From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import Payload ReserveCells IntegerCell SizeSum
  UnicodeJoinFrame UnicodeJoinProbe.

Local Open Scope Z_scope.

Definition uj_local (k : loc) := (use{IntOp i64} (Val k))%E.
Definition uj_test_size s := ssize_overflow (uj_local (uj_n s)) (uj_local (uj_m s)).
Definition uj_combined s := ssize_add (uj_local (uj_n s)) (uj_local (uj_m s)).

Section Lengths.
  Context `{!refinedcG Σ}.
  Implicit Types (n m : nat) (P : iProp Σ).

  Definition uj_measured s n m :=
    (integer_field (uj_n s) i64 (Z.of_nat n) ∗ integer_field (uj_m s) i64 (Z.of_nat m))%I.
  Definition uj_sizes s n m :=
    (uj_measured s n m ∗ integer_field (uj_total s) i64 (Z.of_nat (n + m)))%I.

  Lemma read_uj_local k n :
    ⊢ reads_size (integer_field k i64 (Z.of_nat n)) (uj_local k) (Z.of_nat n).
  Proof. iIntros "!>" (Φ) "Hk Hnext". by iApply (wp_read_integer with "Hk Hnext"). Qed.

  Lemma uj_discard s n m :
    uj_sizes s n m -∗ uj_lengths s.
  Proof.
    iIntros "((Hn & Hm) & Hsum)".
    iSplitL "Hn"; first by iApply forget_integer.
    iSplitL "Hm"; by iApply forget_integer.
  Qed.

  (* The first guard compares left_len with PY_SSIZE_T_MAX - right_len
     and takes the diagnostic branch before evaluating the sum. *)
  Lemma wps_uj_measure e s p q n m P fail next join Q Φ :
    reads_size P (call_ptr (uj_length e) p) (Z.of_nat n) -∗
    reads_size P (call_ptr (uj_length e) q) (Z.of_nat m) -∗
    uj_args s p q -∗ uj_lengths s -∗ P -∗
    ((⌜Z.of_nat (n + m) > max_int i64⌝ -∗ uj_args s p q -∗ uj_lengths s -∗ P -∗
        WPs fail {{ Q, Φ }}) ∧
     (⌜Z.of_nat (n + m) ≤ max_int i64⌝ -∗ uj_args s p q -∗ uj_measured s n m -∗
        uj_total s ↦|it_layout i64| -∗ P -∗ WPs next {{ Q, Φ }})) -∗
    WPs (Val (uj_n s) <-{IntOp i64} size_call_expr (uj_length e) (uj_left s);
      Val (uj_m s) <-{IntOp i64} size_call_expr (uj_length e) (uj_right s);
      if{IntOp i32, join}: uj_test_size s then fail else next) {{ Q, Φ }}.
  Proof.
    iIntros "Hleft Hright [Ha Hb] (Hn & Hm & Hk) HP Hnext".
    iApply (wps_uj_save with "Hleft Ha HP Hn"). iIntros "Ha HP Hn".
    iApply (wps_uj_save with "Hright Hb HP Hm"). iIntros "Hb HP Hm".
    wps_bind. iApply (wp_ssize_overflow _ _ _ _ n m with "[] [] Hn Hm");
      [iApply read_uj_local|iApply read_uj_local|].
    iIntros "Hn Hm". case_bool_decide as Hover.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iDestruct "Hnext" as "[Hfail _]".
      iDestruct (forget_integer with "Hn") as "Hn". iDestruct (forget_integer with "Hm") as "Hm".
      by iApply ("Hfail" with "[] [$Ha $Hb] [$Hn $Hm $Hk] HP").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iDestruct "Hnext" as "[_ Hnext]".
      iApply ("Hnext" with "[] [$Ha $Hb] [$Hn $Hm] Hk HP"). iPureIntro. lia.
  Qed.

  Lemma wps_uj_sum s n m tail Q Φ :
    Z.of_nat (n + m) ≤ max_int i64 ->
    uj_measured s n m -∗ uj_total s ↦|it_layout i64| -∗
    (uj_sizes s n m -∗ WPs tail {{ Q, Φ }}) -∗
    WPs (Val (uj_total s) <-{IntOp i64} uj_combined s; tail) {{ Q, Φ }}.
  Proof.
    iIntros (Hfit) "[Hn Hm] Hk Hnext". wps_bind.
    iApply (wp_ssize_add _ _ _ _ n m _ Hfit with "[] [] Hn Hm");
      [iApply read_uj_local|iApply read_uj_local|].
    iIntros (v Hv) "Hn Hm".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hk"). iIntros "Hk".
    by iApply ("Hnext" with "[$Hn $Hm $Hk]").
  Qed.
End Lengths.
