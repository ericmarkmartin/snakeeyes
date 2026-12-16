From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack.
From SnakeEyes.CPython Require Import ReserveCells UCS4Widen UnicodeJoinFrame UnicodeConcatFrame
  UnicodeEnsure UnicodeConcatTest UnicodeConcatArguments UnicodeJoinEmpty.

Local Open Scope string_scope.

Section Shortcuts.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ) (L M N : iProp Σ).

  Lemma uc_try_map e fmt p L M N :
    uc_try e fmt p L N -∗ (L -∗ M) -∗ uc_try e fmt p M N.
  Proof.
    iIntros "(%P & %ok & Hcheck & HP & Hnext) Hmap".
    iExists P, ok. iFrame "Hcheck HP". iIntros "HP".
    iSpecialize ("Hnext" with "HP"). destruct ok; last done. by iApply "Hmap".
  Qed.

  Definition uc_select e p q M Φ :=
    uj_pick (uc_common e) p q
      (WP call_ptr (uc_from e) q {{ Φ }}) (WP call_ptr (uc_from e) p {{ Φ }}) M.

  Lemma wps_uc_from e s a b x y Φ :
    pointer_word a x -∗ pointer_word b y -∗ uj_temps s -∗
    (a ↦|void*| -∗ b ↦|void*| -∗ uj_temps s -∗ uj_locals s) -∗
    WP call_ptr (uc_from e) x {{ Φ }} -∗
    WPs Return (Call (Val (uc_from e)) [use{PtrOp} (Val a)]%E)
      {{ uc_blocks e s, uc_post s Φ }}.
  Proof.
    iIntros "Ha Hb Hs Hjoin Hcall". wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hout".
    iApply wps_return. iFrame "Hout".
    iApply ("Hjoin" with "[Ha] [Hb] Hs"); by iApply forget_word.
  Qed.

  (* Empty is recognized by comparison with the runtime singleton.
     Concat converts the other operand with PyUnicode_FromObject even
     if it is a subtype. Append has different shortcut effects. *)
  Lemma wp_uc_shortcuts api e p q M Φ :
    fntbl_entry api (uc_body e) -∗ fntbl_entry (uc_ensure e) (uc_ensure_body e) -∗
    uc_args e p q (uc_select e p q M Φ) (Φ (val_of_loc NULL_loc)) -∗
    (∀ s, uj_args s p q -∗ uj_temps s -∗ M -∗
       WPs Goto "#4" {{ uc_blocks e s, uc_post s Φ }}) -∗
    WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hapi Hensure Hargs Hnext".
    iApply (wp_uc_arguments with "Hapi Hensure").
    iApply (uc_try_map with "Hargs"). iIntros "Hsecond".
    iApply (uc_try_map with "Hsecond"). iIntros "Hpick" (s) "Hargs Hs".
    uj_jump. iApply (wps_uj_first with "Hargs Hs Hpick"). iSplit.
    - iIntros "[Ha Hb] Hs Hcall". uj_jump.
      iApply (wps_uc_from with "Hb Ha Hs [] Hcall"). iIntros "Hb Ha Hs". by iFrame.
    - iIntros (z) "Hargs Hs Hmore". uj_jump. uj_jump.
      iApply (wps_uj_second with "Hargs Hs Hmore"). iSplit.
      + iIntros "[Ha Hb] Hs Hcall". uj_jump.
        iApply (wps_uc_from with "Ha Hb Hs [] Hcall"). iIntros "Ha Hb Hs". by iFrame.
      + iIntros "Hargs Hs Hboth". uj_jump.
        by iApply ("Hnext" with "Hargs Hs Hboth").
  Qed.
End Shortcuts.
