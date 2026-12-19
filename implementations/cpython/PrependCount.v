From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import TruthOps LongWord ListTake.

Local Open Scope Z_scope.

Definition pp_total (a : loc) :=
  ((use{IntOp i64} (Val a)) +{IntOp i64, IntOp i64}
    (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)))%E.

Definition pp_test (a : loc) :=
  ((pp_total a) ≤{IntOp i64, IntOp i64, i32}
    (UnOp (CastOp (IntOp i64)) (IntOp size_t)
      ((i2v (mk_array_layout void* 5).(ly_size) size_t) /{IntOp size_t, IntOp size_t}
       (i2v (void*).(ly_size) size_t))))%E.

Section Counts.
  Context `{!refinedcG Σ}.

  (* Keep the signed overflow premise even on the allocation branch.
     The sum is computed first, before conversion to an unsigned count. *)
  Lemma wp_pp_test a v n (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout i64) -> val_to_Z v i64 = Some n -> n + 1 ∈ i64 ->
    a ↦ v -∗ (a ↦ v -∗ Φ (i2v (bool_to_Z (bool_decide (n + 1 ≤ 5))) i32)) -∗
    WP pp_test a {{ Φ }}.
  Proof.
    iIntros (Ha Hv Hrange) "Ha Hnext". rewrite /pp_test.
    iApply wp_left_operand.
    iApply (wp_append_length _ _ _ _ Ha Hv Hrange with "Ha"). iIntros (u Hu) "Ha".
    iApply wp_right_operand. iApply wp_operand.
    iApply (wp_int_arithop _ _ _ _ 40 8 5); [done|done|done|done|].
    iIntros (len Hlen). iNext. iApply (wp_integer_cast _ _ 5); [by eapply val_to_of_Z|done|].
    iIntros (cap Hcap). iApply (wp_int_le _ _ _ (n+1) 5); [done|done|].
    iNext. by iApply ("Hnext" with "Ha").
  Qed.

  Lemma wp_pp_nargs a v n (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout i64) -> val_to_Z v i64 = Some n -> 0 ≤ n < max_int i64 ->
    a ↦ v -∗ (∀ r, ⌜val_to_Z r u64 = Some (n+1)%Z⌝ -∗ a ↦ v -∗ Φ r) -∗
    WP UnOp (CastOp (IntOp u64)) (IntOp i64) (pp_total a) {{ Φ }}.
  Proof.
    intros Ha Hv Hrange. change (0 ≤ n < 2^63-1) in Hrange.
    have Hsum : n + 1 ∈ i64 by change (-2^63 ≤ n+1 ≤ 2^63-1); lia.
    iIntros "Ha Hnext". iApply wp_operand.
    iApply (wp_append_length _ _ _ _ Ha Hv Hsum with "Ha"). iIntros (u Hu) "Ha".
    iApply (wp_integer_cast _ _ (n+1)); first done.
    { change (0 ≤ n+1 ≤ 2^64-1). lia. }
    iIntros (r Hr). by iApply ("Hnext" with "[] Ha").
  Qed.
End Counts.
