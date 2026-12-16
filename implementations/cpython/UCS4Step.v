From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import Stack WideText.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Frame UCS4Room UCS4Input
  UCS4Widen UCS4Group.

Local Open Scope Z_scope.

Definition step_units (group : bool) := if group then 4%nat else 1%nat.

Definition ucs_move (a : loc) width i (next : stmt) :=
  (Val a <-{PtrOp} ucs_at a width i; next)%E.

(* In the four-unit loop the source advances first. The scalar loop
   uses the opposite order after its single unindexed write. *)
Definition ucs_step a width (group : bool) (next : stmt) :=
  if group then ucs_group_stmt a width 0 4
    (ucs_move (cv_iter a) width 4 (ucs_move (cv_out a) LongWidth 4 next))
  else ((!{PtrOp} (Val (cv_out a))) <-{IntOp u32}
    ucs_widen (!{PtrOp} (Val (cv_iter a))) width;
    ucs_move (cv_out a) LongWidth 1 (ucs_move (cv_iter a) width 1 next))%E.

Section Step.
  Context `{!refinedcG Σ}.

  Lemma wps_ucs_move a p width i next Q Φ :
    Z.of_nat i ∈ i32 ->
    loc_in_bounds (source_at p width i) 0 -∗ pointer_word a p -∗
    (pointer_word a (source_at p width i) -∗ WPs next {{ Q, Φ }}) -∗
    WPs ucs_move a width i next {{ Q, Φ }}.
  Proof.
    iIntros (Hi) "#Hb Ha Hnext". rewrite /ucs_move. wps_bind.
    iApply (read_ucs_at _ _ _ _ Hi with "Hb Ha"). iIntros "Ha".
    iDestruct (forget_word with "Ha") as "Ha".
    iApply (wps_store _ _ _ PtrOp with "Ha"); first apply val_of_loc_n_length.
    iIntros (Ha) "Ha". by iApply ("Hnext" with "[$Ha]").
  Qed.

  Lemma wps_ucs_step a width group p d q s next Q Φ :
    length s = step_units group ->
    has_layout_loc d (it_layout (unit_type width)) -> Forall (λ c, c ∈ unit_type width) s ->
    pointer_word (cv_iter a) d -∗ pointer_word (cv_out a) p -∗
    d ↦{q} native_units width s -∗ ucs_room p (length s) -∗
    (pointer_word (cv_iter a) (source_at d width (length s)) -∗
      pointer_word (cv_out a) (ucs_advance p (length s)) -∗
      d ↦{q} native_units width s -∗ p ↦ units UCS4 s -∗ WPs next {{ Q, Φ }}) -∗
    WPs ucs_step a width group next {{ Q, Φ }}.
  Proof.
    iIntros (Hlen Hd Hfit) "Hi Ho Hsrc Hdst Hnext".
    iDestruct (source_end_bounds with "Hsrc") as "#Hend".
    iAssert (loc_in_bounds (ucs_advance p (length s)) 0) as "#Hout".
    { iDestruct (ucs_bound with "Hdst") as "#Hb".
      iApply (loc_in_bounds_offset with "Hb"); first done.
      all: rewrite /ucs_advance; simpl; unfold addr; lia. }
    rewrite /ucs_step. destruct group.
    - change (length s = 4%nat) in Hlen.
      iPoseProof (wps_ucs_group a width p d q 0 s
        (ucs_move (cv_iter a) width 4 (ucs_move (cv_out a) LongWidth 4 next))
        Q Φ ltac:(lia) Hd Hfit) as "Hgroup".
      iEval (rewrite source_at_zero ucs_advance_zero Hlen) in "Hgroup".
      rewrite Hlen. iApply ("Hgroup" with "Hi Ho Hsrc Hdst"). iIntros "Hi Ho Hsrc Hdst".
      iApply (wps_ucs_move _ _ width 4 _ _ _ ltac:(done) with "Hend Hi"). iIntros "Hi".
      iApply (wps_ucs_move _ _ LongWidth 4 _ _ _ ltac:(done) with "Hout Ho"). iIntros "Ho".
      by iApply ("Hnext" with "Hi Ho Hsrc Hdst").
    - destruct s as [|c [|? ?]]; try discriminate.
      inversion Hfit as [|? ? Hc _]; subst.
      have Hsrc : native_units width [c] = i2v c (unit_type width) by apply app_nil_r.
      have Hdst : units UCS4 [c] = i2v c u32 by apply app_nil_r.
      rewrite Hsrc Hdst. iDestruct (ucs_word with "Hdst") as "Hdst".
      iApply (wps_ucs_widen _ _ _ _ _ _ _ _ _ _ _ _ Hd Hc
        with "[] [] Hi Ho Hsrc Hdst"); [iApply read_cursor|iApply read_cursor|].
      iIntros "Hi Ho Hsrc Hdst".
      iApply (wps_ucs_move _ _ LongWidth 1 _ _ _ ltac:(done) with "Hout Ho"). iIntros "Ho".
      iApply (wps_ucs_move _ _ width 1 _ _ _ ltac:(done) with "Hend Hi"). iIntros "Hi".
      by iApply ("Hnext" with "Hi Ho Hsrc Hdst").
  Qed.
End Step.
