From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Frame UCS4Room UCS4Input UCS4Widen NativeRoom.

Local Open Scope Z_scope.

Definition native_group_stmt a width target i count (next : stmt) :=
  fold_right (λ j s, ((ucs_at (cv_out a) target j) <-{IntOp (unit_type target)}
    widen_unit (unit_type target) (ucs_at (cv_iter a) width j) width; s)%E)
    next (seq i count).

Definition ucs_group_stmt a width := native_group_stmt a width LongWidth.
Definition units_widen width target :=
  ∀ c, c ∈ unit_type width -> c ∈ unit_type target.

Lemma units_widen_forall width target s :
  units_widen width target -> Forall (λ c, c ∈ unit_type width) s ->
  Forall (λ c, c ∈ unit_type target) s.
Proof. intros Hw Hfit. eapply Forall_impl; [exact Hfit|exact Hw]. Qed.

Section Group.
  Context `{!refinedcG Σ}.

  (* At index i both representations must fit. A scanner can
     establish the target bound even when the cast narrows. *)
  Lemma wps_native_group_fit a width target p d q i s next Q Φ :
    Forall (λ c, c ∈ unit_type target) s ->
    (i + length s <= 4)%nat ->
    has_layout_loc d (it_layout (unit_type width)) -> Forall (λ c, c ∈ unit_type width) s ->
    pointer_word (cv_iter a) d -∗ pointer_word (cv_out a) p -∗
    source_at d width i ↦{q} native_units width s -∗
    native_room (source_at p target i) target (length s) -∗
    (pointer_word (cv_iter a) d -∗ pointer_word (cv_out a) p -∗
      source_at d width i ↦{q} native_units width s -∗
      source_at p target i ↦ native_units target s -∗ WPs next {{ Q, Φ }}) -∗
    WPs native_group_stmt a width target i (length s) next {{ Q, Φ }}.
  Proof.
    intros Hw. induction s as [|c s IH] in i, Hw |- *.
    - iIntros (_ _ _) "Hi Ho Hd Hp Hnext". iApply ("Hnext" with "Hi Ho Hd").
      by iApply native_room_empty.
    - iIntros (Hcount Hd Hfit) "Hi Ho Hsrc Hdst Hnext".
      inversion Hw as [|? ? Htarget Htail]; subst.
      inversion Hfit as [|? ? Hc Hrest]; subst.
      change (length (c :: s)) with (S (length s)) in Hcount.
      have Hi : Z.of_nat i ∈ i32 by change (-2147483648 ≤ Z.of_nat i ≤ 2147483647); lia.
      have Hstep : (i + 1 = S i)%nat by lia.
      have Halign := source_at_alignment d width i Hd.
      have Hsrc : native_units width (c :: s) = native_units width ([c] ++ s) by done.
      have Hout : native_units target (c :: s) = native_units target ([c] ++ s) by done.
      have Hone : native_units width [c] = i2v c (unit_type width) by apply app_nil_r.
      have Ht : native_units target [c] = i2v c (unit_type target) by apply app_nil_r.
      have Hlen : length (c :: s) = (1 + length s)%nat by done.
      iEval (rewrite Hsrc native_split Hone source_at_add Hstep) in "Hsrc".
      iEval (rewrite Hlen native_rooms source_at_add Hstep native_room_one) in "Hdst".
      iDestruct "Hsrc" as "[Hc Htail]". iDestruct "Hdst" as "[Hcell Hroom]".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hc") as "#Hread".
      iAssert (loc_in_bounds (source_at p target i) 0) as "#Hwrite".
      { iDestruct "Hcell" as (v) "(_ & _ & Hv)". by iApply heap_mapsto_loc_in_bounds_0. }
      iApply (wps_unit_widen _ _ _ _ _ _ _ _ _ c _ _ _ Halign Hc Htarget
        with "[] [] Hi Ho Hc Hcell").
      + by iApply (read_ucs_at _ _ _ _ Hi with "Hread").
      + by iApply (read_ucs_at _ _ _ _ Hi with "Hwrite").
      + iIntros "Hi Ho Hc Hout".
        iApply (IH (S i) Htail ltac:(lia) Hd Hrest with "Hi Ho Htail Hroom").
        iIntros "Hi Ho Htail Houttail".
        iApply ("Hnext" with "Hi Ho [Hc Htail] [Hout Houttail]").
        * rewrite Hsrc native_split Hone source_at_add Hstep. by iFrame.
        * rewrite Hout native_split Ht source_at_add Hstep. by iFrame.
  Qed.

  Lemma wps_native_group a width target p d q i s next Q Φ :
    units_widen width target ->
    (i + length s <= 4)%nat ->
    has_layout_loc d (it_layout (unit_type width)) -> Forall (λ c, c ∈ unit_type width) s ->
    pointer_word (cv_iter a) d -∗ pointer_word (cv_out a) p -∗
    source_at d width i ↦{q} native_units width s -∗
    native_room (source_at p target i) target (length s) -∗
    (pointer_word (cv_iter a) d -∗ pointer_word (cv_out a) p -∗
      source_at d width i ↦{q} native_units width s -∗
      source_at p target i ↦ native_units target s -∗ WPs next {{ Q, Φ }}) -∗
    WPs native_group_stmt a width target i (length s) next {{ Q, Φ }}.
  Proof.
    intros Hw Hlen Hd Hfit. apply (wps_native_group_fit a width target p d q i s);
      [exact (units_widen_forall _ _ _ Hw Hfit)|done|done|done].
  Qed.
  Lemma wps_ucs_group a width p d q i s next Q Φ :
    (i + length s <= 4)%nat ->
    has_layout_loc d (it_layout (unit_type width)) -> Forall (λ c, c ∈ unit_type width) s ->
    pointer_word (cv_iter a) d -∗ pointer_word (cv_out a) p -∗
    source_at d width i ↦{q} native_units width s -∗
    ucs_room (ucs_advance p i) (length s) -∗
    (pointer_word (cv_iter a) d -∗ pointer_word (cv_out a) p -∗
      source_at d width i ↦{q} native_units width s -∗
      ucs_advance p i ↦ units UCS4 s -∗ WPs next {{ Q, Φ }}) -∗
    WPs ucs_group_stmt a width i (length s) next {{ Q, Φ }}.
  Proof.
    apply (wps_native_group a width LongWidth). intros c. exact (unit_widens c width).
  Qed.
End Group.
