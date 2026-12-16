From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Frame UCS4Room UCS4Input
  UCS4Widen UCS4Step FromWideLoad FromWideClass FromWideRoom FromWideGroup.

Local Open Scope Z_scope.

Definition fw_step a width (group : bool) (next : stmt) :=
  if group then fw_group a width 0 4
    (ucs_move (cv_iter a) LongWidth 4 (ucs_move (cv_out a) width 4 next))
  else ((!{PtrOp} (Val (cv_out a))) <-{IntOp (unit_type width)}
    fw_narrow (!{PtrOp} (Val (cv_iter a))) width;
    ucs_move (cv_out a) width 1 (ucs_move (cv_iter a) LongWidth 1 next))%E.

Section Step.
  Context `{!refinedcG Σ}.

  Lemma wps_fw_step a width group p d q s next Q Φ :
    length s = step_units group ->
    has_layout_loc p (it_layout i32) -> Forall (fw_fit width) s ->
    pointer_word (cv_iter a) p -∗ pointer_word (cv_out a) d -∗
    p ↦{q} units Wide s -∗ native_room d width (length s) -∗
    (pointer_word (cv_iter a) (ucs_advance p (length s)) -∗
      pointer_word (cv_out a) (source_at d width (length s)) -∗
      p ↦{q} units Wide s -∗ d ↦ native_units width s -∗ WPs next {{ Q, Φ }}) -∗
    WPs fw_step a width group next {{ Q, Φ }}.
  Proof.
    iIntros (Hlen Hp Hfit) "Hi Ho Hsrc Hdst Hnext".
    iDestruct (fw_bounds _ _ _ _ (Nat.le_refl _) with "Hsrc") as "#Hend".
    iDestruct (native_room_bound with "Hdst") as "#Hout".
    rewrite /fw_step. destruct group.
    - change (length s = 4%nat) in Hlen.
      iPoseProof (wps_fw_group a width p d q 0 s
        (ucs_move (cv_iter a) LongWidth 4 (ucs_move (cv_out a) width 4 next))
        Q Φ ltac:(lia) Hp Hfit) as "Hgroup".
      iEval (rewrite source_at_zero ucs_advance_zero Hlen) in "Hgroup".
      rewrite Hlen. iApply ("Hgroup" with "Hi Ho Hsrc Hdst"). iIntros "Hi Ho Hsrc Hdst".
      iApply (wps_ucs_move _ _ LongWidth 4 _ _ _ ltac:(done) with "Hend Hi"). iIntros "Hi".
      iApply (wps_ucs_move _ _ width 4 _ _ _ ltac:(done) with "Hout Ho"). iIntros "Ho".
      by iApply ("Hnext" with "Hi Ho Hsrc Hdst").
    - destruct s as [|c [|? ?]]; try discriminate.
      inversion Hfit as [|? ? [Hc Hto] _]; subst.
      have Hsrc : units Wide [c] = i2v c i32 by apply app_nil_r.
      have Hdst : native_units width [c] = i2v c (unit_type width) by apply app_nil_r.
      rewrite Hsrc Hdst. iDestruct (native_room_one with "Hdst") as "Hdst".
      iApply (wps_unit_convert _ _ _ _ _ _ _ _ _ _ _ _ _ Hp Hc Hto
        with "[] [] Hi Ho Hsrc Hdst"); [iApply read_cursor|iApply read_cursor|].
      iIntros "Hi Ho Hsrc Hdst".
      iApply (wps_ucs_move _ _ width 1 _ _ _ ltac:(done) with "Hout Ho"). iIntros "Ho".
      iApply (wps_ucs_move _ _ LongWidth 1 _ _ _ ltac:(done) with "Hend Hi"). iIntros "Hi".
      by iApply ("Hnext" with "Hi Ho Hsrc Hdst").
  Qed.
End Step.
