From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Frame UCS4Room UCS4Input
  UCS4Step UCS4Branch UCS4Loop UCS4Mask UCS4Start.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition narrow_again (byte : bool) := if byte then "#8" else "#19".
Definition narrow_done (byte : bool) := if byte then "#10" else "#21".

Lemma round_split width s :
  Forall (λ c, c ∈ unit_type width) s ->
  ∃ xs ys, s = xs ++ ys ∧ length xs = unrolled (length s) ∧
    Forall (λ c, c ∈ unit_type width) xs ∧ Forall (λ c, c ∈ unit_type width) ys.
Proof.
  intros Hfit. exists (take (unrolled (length s)) s), (drop (unrolled (length s)) s).
  have H := unrolled_size (length s). rewrite take_drop length_take Nat.min_l; last lia.
  repeat split; [by apply Forall_take|by apply Forall_drop].
Qed.

Section Loops.
  Context `{!refinedcG Σ}.
  Variable e : ucs_env.
  Variable f : ucs_frame.
  Variable byte : bool.
  Let width := narrow_width byte.
  Let a := narrow_slots f byte.

  Lemma wps_ucs_do_while Φ :
    WPs Goto "#3" {{ ucs_blocks e f, ucs_post f Φ }} -∗
    WPs Goto (narrow_exit byte false) {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "Hnext".
    iApply (wps_goto _ _ _ (Goto (narrow_again byte))); first by destruct byte. iNext.
    iApply (wps_goto _ _ _ (if{IntOp i32, None}: i2v 0 i32
      then Goto (narrow_init byte) else Goto (narrow_done byte))%E); first by destruct byte.
    iNext. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply (wps_goto _ _ _ (Goto "#3")); first by destruct byte. by iNext.
  Qed.

  (* Split only once, at the value computed by the bit mask. The first
     loop consumes precisely the complete groups of four. Its final
     cursor pair is the initial pair of the scalar remainder loop. *)
  Theorem wps_ucs_loops p d s Φ :
    ucs_cursors a width p d (length s) -∗ ucs_input d width s -∗
    ucs_room p (length s) -∗
    (convert_space a -∗ ucs_input d width s -∗ p ↦ units UCS4 s -∗
      WPs Goto "#3" {{ ucs_blocks e f, ucs_post f Φ }}) -∗
    WPs Goto (narrow_test byte true) {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    iIntros "(Hi & Ho & He & Hz & Hs & Hcount) ((%Hd & %Hfit) & %q & %zero & %Hzero & Hsrc & Hzero) Hroom Hnext".
    destruct (round_split width s Hfit) as [xs [ys [-> [Hround [Hx Hy]]]]].
    have Hgroups : length xs = ((length (xs ++ ys) / 4) * step_units true)%nat by done.
    have Hscalar : length ys = (length ys * step_units false)%nat by rewrite /step_units Nat.mul_1_r.
    iEval (rewrite -Hround) in "Hz".
    iEval (rewrite length_app -source_at_add) in "He".
    iEval (rewrite length_app ucs_split) in "Hroom". iDestruct "Hroom" as "[Hfirst Hlast]".
    iEval (rewrite native_split) in "Hsrc". iDestruct "Hsrc" as "[Hxs Hys]".
    iEval (rewrite length_app -source_at_add) in "Hzero".
    have Htail := source_terminator_length _ _ Hzero.
    have Hnonempty : length (native_units width ys ++ zero) ≠ 0%nat by rewrite length_app; lia.
    iApply (wps_ucs_loop e f byte true _ _ _ _ xs (native_units width ys ++ zero) _
      Hgroups Hnonempty Hd Hx with "Hi Ho Hz Hxs [Hys Hzero] Hfirst").
    { rewrite native_append. by iFrame. }
    iIntros "Hi Ho Hz Hxs Hys Hfirst".
    iApply (wps_goto _ _ _ (Goto (narrow_test byte false))); first by destruct byte. iNext.
    iEval (rewrite native_append) in "Hys". iDestruct "Hys" as "[Hys Hzero]".
    iApply (wps_ucs_loop e f byte false _ _ _ _ ys zero _
      Hscalar Htail (source_at_alignment _ _ _ Hd) Hy
      with "Hi Ho He Hys Hzero Hlast").
    iIntros "Hi Ho He Hys Hzero Hlast". iApply wps_ucs_do_while.
    iDestruct (forget_word with "Hi") as "Hi". iDestruct (forget_word with "Ho") as "Ho".
    iDestruct (forget_word with "He") as "He". iDestruct (forget_word with "Hz") as "Hz".
    iApply ("Hnext" with "[$Hs $Hi $Ho $He $Hz $Hcount] [Hxs Hys Hzero] [Hfirst Hlast]").
    - iSplit; first done. iExists q, zero. rewrite native_split length_app -source_at_add. by iFrame.
    - rewrite ucs_join. by iFrame.
  Qed.
End Loops.
