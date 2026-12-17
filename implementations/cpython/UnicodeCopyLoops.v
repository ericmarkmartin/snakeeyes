From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit NativeRoom UCS4Frame UCS4Input
  UCS4Span UCS4Mask UCS4Group UCS4Step UCS4Loop UCS4Loops UnicodeCopyFrame UnicodeCopyCases.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Loops.
  Context `{!refinedcG Σ}.

  Definition cw_cursors a width p d n :=
    (pointer_word (cv_iter a) d ∗ pointer_word (cv_out a) p ∗
     pointer_word (cv_end a) (source_at d width n) ∗
     pointer_word (cv_until a) (source_at d width (unrolled n)) ∗
     cv_count a ↦|it_layout i64|)%I.

  Lemma cw_live d q width s i :
    0 < character_count s ->
    d ↦{q} native_units width s ⊢ alloc_alive_loc (source_at d width i).
  Proof.
    intros Hn. iIntros "Hsrc". iApply (alloc_alive_loc_mono d); first done.
    iApply (heap_mapsto_alive with "Hsrc").
    have H := native_length width s. have := unit_positive width. nia.
  Qed.

  (* The worker returns immediately for a zero count. On this path
     the nonempty payload itself witnesses liveness through both loops,
     even after the final cursor reaches one past the last unit. *)
  Lemma wps_native_loops a width target (test step exit : bool -> string)
      (Q : gmap string stmt) p d q s Φ :
    (∀ group, Q !! test group = Some (native_test a group (step group) (exit group))) ->
    (∀ group, Q !! step group = Some (native_step a width target group (Goto (test group)))) ->
    Q !! exit true = Some (Goto (test false)) ->
    0 < character_count s ->
    has_layout_loc d (it_layout (unit_type width)) -> Forall (λ c, c ∈ unit_type width) s ->
    Forall (λ c, c ∈ unit_type target) s ->
    cw_cursors a width p d (length s) -∗ d ↦{q} native_units width s -∗
    native_room p target (length s) -∗
    (cw_temps a -∗ d ↦{q} native_units width s -∗ p ↦ native_units target s -∗
      WPs Goto (exit false) {{ Q, Φ }}) -∗
    WPs Goto (test true) {{ Q, Φ }}.
  Proof.
    iIntros (Htest Hstep Hexit Hn Hd Hfit Htarget) "(Hi & Ho & He & Hz & Hcount) [Hsrc Hlive] Hroom Hnext".
    destruct (round_split width s Hfit) as [xs [ys [-> [Hround [Hx Hy]]]]].
    apply Forall_app in Htarget as [Htx Hty].
    have Hgroups : length xs = ((length (xs ++ ys) / 4) * step_units true)%nat by done.
    have Hscalar : length ys = (length ys * step_units false)%nat by rewrite /step_units Nat.mul_1_r.
    iEval (rewrite -Hround) in "Hz".
    iEval (rewrite length_app -source_at_add) in "He".
    iEval (rewrite length_app native_rooms) in "Hroom". iDestruct "Hroom" as "[Hfirst Hlast]".
    iEval (rewrite native_split) in "Hsrc". iDestruct "Hsrc" as "[Hxs Hys]".
    iApply (wps_native_loop_fit a width target true _ _ _ _ _ _ _ _ xs
      (d ↦{q / 2} native_units width (xs ++ ys))%I _ Htx
      (Htest true) (Hstep true)
      Hgroups (cw_live _ _ _ _ _ Hn) Hd Hx with "Hi Ho Hz Hxs Hlive Hfirst").
    iIntros "Hi Ho Hz Hxs Hlive Hfirst".
    iApply (wps_goto _ _ _ _ Hexit). iNext.
    have Hlive : d ↦{q / 2} native_units width (xs ++ ys) ⊢
        alloc_alive_loc (source_at (source_at d width (length xs)) width (length ys)).
    { rewrite source_at_add. exact (cw_live _ _ _ _ _ Hn). }
    iApply (wps_native_loop_fit a width target false _ _ _ _ _ _ _ _ ys
      (d ↦{q / 2} native_units width (xs ++ ys))%I _ Hty
      (Htest false) (Hstep false)
      Hscalar Hlive (source_at_alignment _ _ _ Hd) Hy with "Hi Ho He Hys Hlive Hlast").
    iIntros "Hi Ho He Hys Hlive Hlast".
    iDestruct (forget_word with "Hi") as "Hi". iDestruct (forget_word with "Ho") as "Ho".
    iDestruct (forget_word with "He") as "He". iDestruct (forget_word with "Hz") as "Hz".
    iApply ("Hnext" with "[$Hi $Ho $He $Hz $Hcount] [Hxs Hys Hlive] [Hfirst Hlast]").
    - iSplitL "Hxs Hys"; last done. rewrite native_split. by iFrame.
    - rewrite native_split. by iFrame.
  Qed.

  Variable e : cc_symbols.
  Variable f : cc_frame.
  Variable route : cw_route.
  Let width := cw_source route.
  Let target := cw_target route.
  Let a := cw_slots f route.

  Lemma wps_cw_exit Φ :
    WPs Goto "#2" {{ cc_blocks e f, cc_post e f Φ }} -∗
    WPs Goto (cw_exit route false) {{ cc_blocks e f, cc_post e f Φ }}.
  Proof.
    iIntros "Hnext".
    iApply (wps_goto _ _ _ (Goto (cw_again route))); first by destruct route. iNext.
    iApply (wps_goto _ _ _ (if{IntOp i32, None}: i2v 0 i32
      then Goto (cw_init route) else Goto (cw_done route))%E); first by destruct route.
    iNext. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    iApply (wps_goto _ _ _ (Goto "#2")); first by destruct route. by iNext.
  Qed.

  Lemma wps_cw_loops p d q s Φ :
    0 < character_count s ->
    has_layout_loc d (it_layout (unit_type width)) -> Forall (λ c, c ∈ unit_type width) s ->
    cw_cursors a width p d (length s) -∗ d ↦{q} native_units width s -∗
    native_room p target (length s) -∗
    (cw_temps a -∗ d ↦{q} native_units width s -∗ p ↦ native_units target s -∗
      WPs Goto "#2" {{ cc_blocks e f, cc_post e f Φ }}) -∗
    WPs Goto (cw_test route true) {{ cc_blocks e f, cc_post e f Φ }}.
  Proof.
    iIntros (Hn Hd Hfit) "Hc Hsrc Hroom Hnext".
    iApply (wps_native_loops a width target (cw_test route) (cw_body route) (cw_exit route)
      (cc_blocks e f) p d q s (cc_post e f Φ) (cw_test_lookup e f route)
      (cw_body_lookup e f route) ltac:(by destruct route) Hn Hd Hfit
      (units_widen_forall _ _ _ (cw_widens route) Hfit) with "Hc Hsrc Hroom").
    iIntros "Htemps Hsrc Hdst". iApply wps_cw_exit. by iApply ("Hnext" with "Htemps Hsrc Hdst").
  Qed.
End Loops.
