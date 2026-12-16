From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Frame UCS4Room UCS4Input
  UCS4Step UCS4Branch UCS4Mask FromWideWord FromWideScanFrame FromWideFrame FromWideLimit
  FromWideClass FromWideRoom FromWideDispatch FromWideBranch FromWideLoop FromWideStart.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition fw_again (byte : bool) := if byte then "#11" else "#15".
Definition fw_done (byte : bool) := if byte then "#13" else "#17".

Section Loops.
  Context `{!refinedcG Σ}.
  Variable e : from_wide_env.
  Variable r : wide_read.
  Variable f : from_frame.
  Variable byte : bool.
  Let width := narrow_width byte.
  Let a := fw_slots f byte.

  Lemma wps_fw_do_while Φ :
    WPs Goto "#7" {{ fw_blocks e r f, fw_post f Φ }} -∗
    WPs Goto (fw_exit byte false) {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros "Hnext".
    iApply (wps_goto _ _ _ (Goto (fw_again byte))); first by destruct byte, r. iNext.
    iApply (wps_goto _ _ _ (if{IntOp i32, None}: i2v 0 i32
      then Goto (fw_label width) else Goto (fw_done byte))%E); first by destruct byte, r.
    iNext. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply (wps_goto _ _ _ (Goto "#7")); first by destruct byte, r. by iNext.
  Qed.

  Theorem wps_fw_loops p d s Φ :
    s ≠ [] -> has_layout_loc p (it_layout i32) -> Forall (fw_fit width) s ->
    fw_cursors a p d (length s) -∗ p ↦ units Wide s -∗ native_room d width (length s) -∗
    (fw_convert a -∗ p ↦ units Wide s -∗ d ↦ native_units width s -∗
      WPs Goto "#7" {{ fw_blocks e r f, fw_post f Φ }}) -∗
    WPs Goto (fw_test byte true) {{ fw_blocks e r f, fw_post f Φ }}.
  Proof.
    iIntros (Hne Hp Hfit) "(Hi & Ho & He & Hz & Hcount) [Hkeep Hsrc] Hroom Hnext".
    have Hparts : ∃ xs ys, s = xs ++ ys ∧ length xs = unrolled (length s).
    { exists (take (unrolled (length s)) s), (drop (unrolled (length s)) s).
      by rewrite take_drop length_take Nat.min_l; last apply unrolled_size. }
    destruct Hparts as [xs [ys [-> Hround]]]. rewrite Forall_app in Hfit. destruct Hfit as [Hx Hy].
    have Hgroups : length xs = ((length (xs ++ ys) / 4) * step_units true)%nat by done.
    have Hscalar : length ys = (length ys * step_units false)%nat by rewrite /step_units Nat.mul_1_r.
    iEval (rewrite -Hround) in "Hz".
    iEval (rewrite length_app -ucs_advance_add) in "He".
    iEval (rewrite length_app native_rooms) in "Hroom". iDestruct "Hroom" as "[Hfirst Hlast]".
    iEval (rewrite wide_split) in "Hsrc". iDestruct "Hsrc" as "[Hxs Hys]".
    iApply (wps_fw_loop e r f byte true _ _ _ _ xs _ _
      Hgroups (fw_live_start p _ _ Hne) Hp Hx with "Hi Ho Hz Hkeep Hxs Hfirst").
    iIntros "Hi Ho Hz Hkeep Hxs Hfirst".
    iApply (wps_goto _ _ _ _ (fw_next_lookup e r f byte)). iNext.
    iApply (wps_fw_loop e r f byte false _ _ _ _ ys _ _ Hscalar
      (fw_live_next _ _ _ (fw_live_start p _ _ Hne)) (ucs_alignment _ _ Hp) Hy
      with "Hi Ho He Hkeep Hys Hlast").
    iIntros "Hi Ho He Hkeep Hys Hlast". iApply wps_fw_do_while.
    iDestruct (forget_word with "Hi") as "Hi". iDestruct (forget_word with "Ho") as "Ho".
    iDestruct (forget_word with "He") as "He". iDestruct (forget_word with "Hz") as "Hz".
    iApply ("Hnext" with "[$Hi $Ho $He $Hz $Hcount] [Hkeep Hxs Hys] [Hfirst Hlast]").
    - iEval (rewrite wide_split) in "Hkeep". rewrite wide_split.
      iDestruct "Hkeep" as "[Hleft Hright]".
      iCombine "Hleft Hxs" as "$". iCombine "Hright Hys" as "$".
    - rewrite native_split. by iFrame.
  Qed.
End Loops.
