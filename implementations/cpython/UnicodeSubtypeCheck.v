From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import IntegerCell SequenceCheck TypeChecks FieldValidity
  Probe Increment CountWord GCHeader ObjectDropType UnicodeModifiable UnicodeMoveProbe
  UnicodeSubtypeSource.

Local Open Scope Z_scope.

Lemma us_not_modifiable m t c hash :
  t.2 ≠ (mo_base m).2 -> modifiable m (WriteInfo t 1 hash (us_bits c)) = false.
Proof.
  intros Hne. rewrite /modifiable /same_type /= (bool_decide_eq_false_2 _ Hne).
  by repeat case_bool_decide.
Qed.

Section Checks.
  Context `{!refinedcG Σ}.

  Definition us_unique p t c hash :=
    (low_count p 1 ∗ upper_half p ∗ (loc_in_bounds p 40 ∗ integer_field (p +ₗ 24) i64 hash) ∗
      us_state p c ∗ type_word p t)%I.

  Definition us_types m t flags baseflags :=
    (type_flags t flags ∗ type_flags (mo_base m) baseflags)%I.

  (* Even count one and an uncached hash cannot authorize in-place
     modification of a subtype. The final type comparison uses the
     actual type object's address. *)
  Lemma us_modify m api p t c hash flags baseflags :
    t.2 ≠ (mo_base m).2 -> modify_entries m api -∗
    reads_flag (us_unique p t c hash ∗ us_types m t flags baseflags) (call_ptr api p) false.
  Proof.
    iIntros (Hty) "#Hcode".
    iPoseProof "Hcode" as "(_ & _ & _ & #Hhash & _ & #Htype & _)".
    iPoseProof (um_hash_word _ p hash with "Hhash") as "#Hread".
    iPoseProof (us_state_access p c) as "#Hstate".
    iPoseProof (wp_Py_TYPE_word _ p t with "Htype") as "#Hget".
    iPoseProof (read_unicode_modifiable_from m api p (WriteInfo t 1 hash (us_bits c))
      _ _ _ (us_types m t flags baseflags) with
      "Hread Hstate Hget Hcode [] []") as "#Hmodify".
    - iApply (valid_inside _ (type_flags t flags)); last iApply int_field_valid.
      by iIntros "!> [$ _]".
    - iApply (valid_inside _ (type_flags (mo_base m) baseflags)); last iApply int_field_valid.
      by iIntros "!> [_ $]".
    - iEval (rewrite (us_not_modifiable _ _ _ _ Hty)) in "Hmodify". done.
  Qed.
End Checks.
