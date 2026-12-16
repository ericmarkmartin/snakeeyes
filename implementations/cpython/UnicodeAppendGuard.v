From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Branch.
From SnakeEyes.CPython Require Import Fields Probe ReserveCells UCS4Widen UCS4Allocate
  UnicodeJoinFrame UnicodeJoinGuard.

Local Open Scope Z_scope.

Definition ua_null (a : loc) :=
  (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a)) (Val NULL_loc))%E.

Definition ua_invalid e s :=
  ((((ua_null (uj_right s)) ||{IntOp i32, IntOp i32, i32} (ua_null (uj_left s)))
     ||{IntOp i32, IntOp i32, i32} (uj_missing e (uj_left s)))
     ||{IntOp i32, IntOp i32, i32} (uj_missing e (uj_right s)))%E.

Definition ua_either (p q : loc) :=
  bool_decide (q = NULL_loc) || bool_decide (p = NULL_loc).
Definition ua_rejected p q left right := ua_either p q || negb left || negb right.

Section Guard.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Lemma flag_or_guarded P a b x y :
    reads_flag P a x -∗
    (□ (⌜x = false⌝ -∗ reads_flag P b y)) -∗
    reads_flag P (LogicalOr (IntOp i32) (IntOp i32) i32 a b) (x || y).
  Proof.
    iIntros "#Ha #Hb !>" (Φ) "HP HΦ". rewrite /LogicalOr.
    iApply (flag_branch with "Ha HP"). iIntros "HP". destruct x.
    - iApply @wp_value. by iApply ("HΦ" with "[] HP").
    - iPoseProof ("Hb" with "[]") as "#Hread"; first done.
      iApply (flag_branch with "Hread HP"). iIntros "HP".
      destruct y; iApply @wp_value; by iApply ("HΦ" with "[] HP").
  Qed.

  Definition ua_testable p :=
    (if bool_decide (p = NULL_loc) then emp else loc_in_bounds p 0)%I.

  Lemma read_ua_null a p :
    ua_testable p -∗ reads_flag (pointer_word a p) (ua_null a) (bool_decide (p = NULL_loc)).
  Proof.
    rewrite /ua_testable. case_bool_decide as Hz.
    all: iIntros "#Htest !>" (Φ) "Ha Hnext"; iApply wp_left_operand;
      iApply (read_cursor with "Ha"); iIntros "Ha".
    - subst p. iApply (wp_null_value_left _ _ (val_to_of_loc NULL_loc)).
      by iApply ("Hnext" with "[] Ha").
    - iApply (wp_test_nonnull with "Htest"). by iApply ("Hnext" with "[] Ha").
  Qed.

  (* A missing right operand suppresses both type accesses.
     A rejected left operand suppresses the right type access. *)
  Definition ua_checks e p q P left right :=
    (ua_testable q ∗ (□ (⌜q ≠ NULL_loc⌝ -∗ ua_testable p)) ∗
      (□ (⌜ua_either p q = false⌝ -∗ uj_check e p P left)) ∗
      (□ (⌜ua_either p q || negb left = false⌝ -∗ uj_check e q P right)))%I.

  Lemma read_ua_invalid e s p q P left right :
    ua_checks e p q P left right -∗
    reads_flag (uj_args s p q ∗ P) (ua_invalid e s) (ua_rejected p q left right).
  Proof.
    iIntros "(Hq & #Hp & #Hl & #Hr)". rewrite /ua_rejected /ua_invalid.
    iApply (flag_or_guarded with "[Hq] []").
    - iApply (flag_or_guarded with "[Hq] []").
      + iApply (flag_or_guarded with "[Hq] []").
        * iApply (flag_access _ (pointer_word (uj_right s) q) with "[] [Hq]").
          { iIntros "!> [[Ha Hb] HP]". iFrame "Hb". iIntros "Hb". by iFrame. }
          by iApply read_ua_null.
        * iIntros "!> %Hq". apply bool_decide_eq_false_1 in Hq.
          iPoseProof ("Hp" $! Hq) as "Hleft".
          iApply (flag_access _ (pointer_word (uj_left s) p) with "[] [Hleft]").
          { iIntros "!> [[Ha Hb] HP]". iFrame "Ha". iIntros "Ha". by iFrame. }
          by iApply read_ua_null.
      + iIntros "!> %Hok". iPoseProof ("Hl" $! Hok (uj_left s)) as "#Htest".
        iApply (flag_access with "[] Htest"). iIntros "!> [[Ha Hb] HP]".
        iFrame "Ha HP". iIntros "[Ha HP]". by iFrame.
    - iIntros "!> %Hok". iPoseProof ("Hr" $! Hok (uj_right s)) as "#Htest".
      iApply (flag_access with "[] Htest"). iIntros "!> [[Ha Hb] HP]".
      iFrame "Hb HP". iIntros "[Hb HP]". by iFrame.
  Qed.
End Guard.
