From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen UCS4Start TruthDispatch UnicodeJoinFrame.

Definition uj_equal (a b : loc) :=
  (BinOp (EqOp i32) PtrOp PtrOp (use{PtrOp} (Val a)) (use{PtrOp} (Val b)))%E.

Section Pick.
  Context `{!refinedcG Σ}.
  Implicit Types (left right both : iProp Σ).

  (* Only the second equality needs a live right pointer. Each
     comparison restores the data that established both lifetimes. *)
  Definition uj_matches (p z : loc) left right :=
    (∃ P, valid_pointer P p ∗ valid_pointer P z ∗ P ∗
      (P -∗ if bool_decide (p.2 = z.2) then left else right))%I.

  Definition uj_pick e p q left right both :=
    (WP Call (Val (uj_empty e)) [] {{ v, ∃ z : loc, ⌜v = val_of_loc z⌝ ∗
      uj_matches p z left (uj_matches q z right both) }})%I.

  Lemma wps_uj_compare a b p z left right yes no join blocks Φ :
    pointer_word a p -∗ pointer_word b z -∗ uj_matches p z left right -∗
    ((pointer_word a p -∗ pointer_word b z -∗ left -∗ WPs yes {{ blocks, Φ }}) ∧
     (pointer_word a p -∗ pointer_word b z -∗ right -∗ WPs no {{ blocks, Φ }})) -∗
    WPs (if{IntOp i32, join}: uj_equal a b then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros "Ha Hb (%P & #Hp & #Hz & HP & Hafter) Hnext".
    iAssert (loc_in_bounds p 0) as "#Hbp". { iDestruct ("Hp" with "HP") as "[$ _]". }
    iAssert (loc_in_bounds z 0) as "#Hbz". { iDestruct ("Hz" with "HP") as "[$ _]". }
    wps_bind. rewrite /uj_equal. iApply wp_left_operand. iApply (read_cursor with "Ha").
    iIntros "Ha". iApply wp_right_operand. iApply (read_cursor with "Hb"). iIntros "Hb".
    iApply (wp_ptr_relop with "Hbp Hbz");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|done|].
    iSplit. { iDestruct ("Hp" with "HP") as "[_ $]". }
    iSplit. { iDestruct ("Hz" with "HP") as "[_ $]". }
    iNext. iApply wps_if; first apply i2v_bool_Some. iSpecialize ("Hafter" with "HP").
    destruct (bool_decide (p.2 = z.2)).
    - iDestruct "Hnext" as "[Hnext _]". by iApply ("Hnext" with "Ha Hb Hafter").
    - iDestruct "Hnext" as "[_ Hnext]". by iApply ("Hnext" with "Ha Hb Hafter").
  Qed.

  Definition uj_cached s z :=
    (uj_result s ↦|void*| ∗ pointer_word (uj_blank s) z ∗ uj_lengths s ∗ uj_maxima s)%I.

  Lemma wps_uj_first e s p q left right both yes no join blocks Φ :
    uj_args s p q -∗ uj_temps s -∗ uj_pick e p q left right both -∗
    ((uj_args s p q -∗ uj_temps s -∗ left -∗ WPs yes {{ blocks, Φ }}) ∧
     (∀ z, uj_args s p q -∗ uj_cached s z -∗ uj_matches q z right both -∗
       WPs no {{ blocks, Φ }})) -∗
    WPs (Val (uj_blank s) <-{PtrOp} Call (Val (uj_empty e)) [];
      if{IntOp i32, join}: uj_equal (uj_left s) (uj_blank s) then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros "[Ha Hb] (Hr & Hz & Hrest) Hpick Hnext". wps_bind.
    iApply (wp_wand with "Hpick"). iIntros (v) "(%z & -> & Hmatch)".
    iApply (wps_set_word with "Hz"). iIntros "Hz".
    iApply (wps_uj_compare with "Ha Hz Hmatch"). iSplit.
    - iIntros "Ha Hz Hyes". iDestruct "Hnext" as "[Hnext _]".
      iPoseProof (forget_word with "Hz") as "Hz".
      by iApply ("Hnext" with "[$Ha $Hb] [$Hr $Hz $Hrest] Hyes").
    - iIntros "Ha Hz Hmore". iDestruct "Hnext" as "[_ Hnext]".
      by iApply ("Hnext" with "[$Ha $Hb] [$Hr $Hz $Hrest] Hmore").
  Qed.

  Lemma wps_uj_second s p q z right both yes no join blocks Φ :
    uj_args s p q -∗ uj_cached s z -∗ uj_matches q z right both -∗
    ((uj_args s p q -∗ uj_temps s -∗ right -∗ WPs yes {{ blocks, Φ }}) ∧
     (uj_args s p q -∗ uj_temps s -∗ both -∗ WPs no {{ blocks, Φ }})) -∗
    WPs (if{IntOp i32, join}: uj_equal (uj_right s) (uj_blank s) then yes else no) {{ blocks, Φ }}.
  Proof.
    iIntros "[Ha Hb] (Hr & Hz & Hrest) Hmatch Hnext".
    iApply (wps_uj_compare with "Hb Hz Hmatch"). iSplit.
    - iIntros "Hb Hz Hyes". iDestruct "Hnext" as "[Hnext _]".
      iPoseProof (forget_word with "Hz") as "Hz".
      by iApply ("Hnext" with "[$Ha $Hb] [$Hr $Hz $Hrest] Hyes").
    - iIntros "Hb Hz Hno". iDestruct "Hnext" as "[_ Hnext]".
      iPoseProof (forget_word with "Hz") as "Hz".
      by iApply ("Hnext" with "[$Ha $Hb] [$Hr $Hz $Hrest] Hno").
  Qed.
End Pick.
