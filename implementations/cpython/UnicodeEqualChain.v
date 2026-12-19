From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import Probe UnicodeAppendGuard UnicodeUTF8EqualCode
  UnicodeEqualEncoding UnicodeEqualMatch UnicodeEqualRange UnicodeEqualByte UnicodeEqualSpace.

Local Open Scope Z_scope.

(* The C tests associate to the left. Each additional disjunct can
   use the fact that every earlier test, including the length guard,
   returned false. *)
Fixpoint ue_chain a k (j : nat) (parts : list ue_part) (test : expr) : expr :=
  match parts with
  | [] => test
  | part :: rest => ue_chain a k (S j) rest
      (LogicalOr (IntOp i32) (IntOp i32) i32 test (ue_different a k j part))
  end.

Definition ue_tests api a b k w :=
  ue_chain a k 0 (ue_parts w) (ue_gate api a b k w).

Section Chain.
  Context `{!refinedcG Σ}.

  Lemma read_ue_chain a b k q β bs i c j parts test skip :
    0 ≤ c -> Forall ue_valid_part parts -> (j + length parts ≤ 4)%nat ->
    (skip = false -> (i + j + length parts ≤ length bs)%nat) ->
    reads_flag (ue_operands a b k q β bs i c) test skip -∗
    reads_flag (ue_operands a b k q β bs i c) (ue_chain a k j parts test)
      (skip || ue_diff parts c (drop j (ue_rest bs i))).
  Proof.
    intros Hc Hparts. induction Hparts as [|part rest Hpart Hrest IH] in j, test, skip |- *.
    - intros _ _. rewrite /= orb_false_r. iIntros "$".
    - rewrite length_cons. intros Hlen Hroom. iIntros "#Hprev".
      cbn [ue_chain ue_diff]. rewrite orb_assoc drop_drop lookup_drop Nat.add_0_r Nat.add_1_r.
      iApply (IH (S j) _ _ ltac:(lia) with "[]").
      + rewrite orb_false_iff. intros [H _]. specialize (Hroom H). lia.
      + iApply (flag_or_guarded with "Hprev []"). iIntros "!> %Hclear".
        specialize (Hroom Hclear). iApply read_ue_different; [done|done|lia|lia].
  Qed.

  Theorem read_ue_tests api a b k q β bs i c :
    0 ≤ c -> ue_range bs i -> fntbl_entry api impl_Py_UNICODE_IS_SURROGATE -∗
    reads_flag (ue_operands a b k q β bs i c) (ue_tests api a b k (ue_form c))
      (ue_failure (ue_form c) c (ue_rest bs i)).
  Proof.
    iIntros (Hc Hr) "Hapi".
    iPoseProof (read_ue_gate _ a b k q β _ _ c (ue_form c) Hr with "Hapi") as "#Hgate".
    iApply (read_ue_chain _ _ _ _ _ _ _ _ 0 (ue_parts (ue_form c)) _ _ Hc
      (ue_parts_valid _) with "Hgate").
    - apply (proj2 (ue_count_range _)).
    - rewrite ue_guard_clear; last apply Nat2Z.is_nonneg. intros [_ Hroom].
      rewrite ue_rest_length /ue_count in Hroom.
      destruct Hr as [[_ Hi] _]. lia.
  Qed.
End Chain.
