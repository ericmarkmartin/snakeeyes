From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Ssize Branch.
From SnakeEyes.CPython Require Import Fields Probe TruthDispatch TypeChecks SetSize
  Payload GCHeader InitVar ObjectDropType SizeWord GCLinkFields ReserveCells ListNewCode
  ListFreelist TupleArrayFrame TuplePoolFields TupleFreeCode TuplePushFrame TuplePushCheck TuplePushWrite.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Index.
  Context `{!refinedcG Σ}.

  (* Rejected sizes need no bucket ownership. Rejected counters or
     subtypes leave the head and the first tuple element untouched. *)
  Definition push_action e t interp p j k (Φ : val -> iProp Σ) :=
    (if push_allowed e j k t then
       ∃ next, push_space interp j p next ∗ (pushed interp j k p next -∗ Φ (i2v 1 i32))
     else push_counter interp j k -∗ Φ (i2v 0 i32))%I.

  Definition push_request e t interp p n k (Φ : val -> iProp Σ) :=
    (if decide (n = 0) then Φ (i2v 0 i32)
     else push_counter interp (n-1) k ∗ push_action e t interp p (n-1) k Φ)%I.

  Lemma wps_size_index P len n i s blocks Φ :
    0 < n -> reads_size P len n -∗ P -∗ i ↦|it_layout i64| -∗
    (P -∗ number i (n-1) -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (Val i <-{IntOp i64} len -{IntOp i64, IntOp i64}
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 1 i32)); s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hn) "#Hsize HP Hi Hnext".
    wps_bind. iApply wp_left_operand.
    iApply ("Hsize" with "HP"). iIntros (v Hv) "HP".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    have Hrange : n-1 ∈ i64.
    { have Hfit := val_to_Z_in_range _ _ _ Hv.
      change (-9223372036854775808 ≤ n ≤ 9223372036854775807) in Hfit.
      change (-9223372036854775808 ≤ n-1 ≤ 9223372036854775807). lia. }
    iApply (wp_int_arithop _ _ _ _ n 1 (n-1)); [done|done|done|done|].
    iIntros (u Hu). iNext. have Hval := val_to_of_Z _ _ _ _ Hu.
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first exact (val_to_Z_length _ _ _ Hval).
    iIntros (Hi) "Hi".
    iApply ("Hnext" with "HP [Hi]"). by iExists u; iFrame.
  Qed.

  Lemma wps_push_index e f t interp p n k S T Φ :
    has_layout_loc (pf_op f) void* -> has_layout_loc (pf_lists f) void* -> 0 < n ->
    loc_in_bounds interp (ly_size ListNewCode.struct__is) -∗
    reads_size (pf_op f ↦ val_of_loc p ∗ S) (size_call_expr (push_size e) (pf_op f)) n -∗
    reads_flag (pf_op f ↦ val_of_loc p ∗ T)
      (type_test (push_exact e) (push_base e) (object_arg (pf_op f))) (same_type t (push_base e)) -∗
    pf_op f ↦ val_of_loc p -∗ pf_lists f ↦ val_of_loc (object_freelists interp) -∗
    pf_index f ↦|it_layout i64| -∗ S -∗ T -∗
    push_request e t interp p n k (λ v, S -∗ T -∗ Φ v) -∗
    WPs Goto "#1" {{ push_blocks e f, push_post f Φ }}.
  Proof.
    iIntros (Hp Ha Hn) "#Hb #Hsize #Htest Hp Ha Hi HS HT Hreq".
    iEval (rewrite /push_request decide_False; last lia) in "Hreq".
    iDestruct "Hreq" as "[Hk Hact]".
    push_jump. iApply (wps_size_index _ _ _ _ _ _ _ Hn with "Hsize [$Hp $HS] Hi").
    iIntros "[Hp HS] Hi".
    iAssert (push_locals f interp (n-1) k) with "[Ha Hi Hk]" as "Hloc".
    { by iFrame. }
    iPoseProof (read_push_guard e f _ (n-1) k t _ Ha with "Hb Htest") as "#Hguard".
    wps_bind. iApply ("Hguard" with "[$Hloc $Hp $HT]").
    iIntros (r Hr) "(Hloc & Hp & HT)".
    iApply (wps_if _ _ _ _ _ _ _ _ Hr).
    rewrite /push_action. destruct (push_allowed e (n-1) k t) eqn:Hcheck.
    - rewrite /push_allowed !andb_true_iff in Hcheck.
      destruct Hcheck as (((Hj & Hcap) & Hpos) & _).
      apply bool_decide_eq_true in Hj, Hcap, Hpos.
      iDestruct "Hact" as (next) "[Hspace Hnext]".
      iApply (wps_tuple_push e f interp (n-1) k p next Φ Ha Hp Hj (conj Hpos Hcap)
        with "Hb Hp Hloc Hspace"). iIntros "Hlinks". by iApply ("Hnext" with "Hlinks HS HT").
    - iApply (wps_tuple_rejected _ _ _ _ _ _ _ Ha Hp with "Hp Hloc").
      iIntros "Hk". by iApply ("Hact" with "Hk HS HT").
  Qed.
End Index.
