From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Frame UCS4Room UCS4Input
  UCS4Widen UCS4Group UCS4Step UCS4Branch NativeRoom.

Local Open Scope Z_scope.

Lemma convert_prefix (P : Z -> Prop) group s k :
  length s = (S k * step_units group)%nat -> Forall P s ->
  ∃ block rest, s = block ++ rest ∧ length block = step_units group ∧
    length rest = (k * step_units group)%nat ∧
    Forall P block ∧ Forall P rest.
Proof.
  intros Hsize Hfit. exists (take (step_units group) s), (drop (step_units group) s).
  rewrite take_drop length_take length_drop Nat.min_l; last lia.
  repeat split; [lia|by apply Forall_take|by apply Forall_drop].
Qed.

Lemma ucs_prefix width group s k :
  length s = (S k * step_units group)%nat -> Forall (λ c, c ∈ unit_type width) s ->
  ∃ block rest, s = block ++ rest ∧ length block = step_units group ∧
    length rest = (k * step_units group)%nat ∧
    Forall (λ c, c ∈ unit_type width) block ∧ Forall (λ c, c ∈ unit_type width) rest.
Proof. apply convert_prefix. Qed.

Definition native_test a group step done_ :=
  (if{IntOp i32, None}: (use{PtrOp} (Val (cv_iter a))) <{PtrOp, PtrOp, i32}
       (use{PtrOp} (Val (loop_limit a group)))
   then Goto step
   else Goto done_)%E.

Section Native.
  Context `{!refinedcG Σ}.

  (* A single proof covers the scalar and unrolled loops emitted by
     _PyUnicode_CONVERT_BYTES. The three labels and the cursor cells
     come from the concrete function's control-flow graph. *)
  Lemma wps_native_loop_fit a width target group test step done_ (Q : gmap string stmt)
      k d p q s (P : iProp Σ) Φ :
    Forall (λ c, c ∈ unit_type target) s ->
    Q !! test = Some (native_test a group step done_) ->
    Q !! step = Some (native_step a width target group (Goto test)) ->
    length s = (k * step_units group)%nat ->
    (P ⊢ alloc_alive_loc (source_at d width (length s))) ->
    has_layout_loc d (it_layout (unit_type width)) -> Forall (λ c, c ∈ unit_type width) s ->
    pointer_word (cv_iter a) d -∗ pointer_word (cv_out a) p -∗
    pointer_word (loop_limit a group) (source_at d width (length s)) -∗
    d ↦{q} native_units width s -∗ P -∗
    native_room p target (length s) -∗
    (pointer_word (cv_iter a) (source_at d width (length s)) -∗
     pointer_word (cv_out a) (source_at p target (length s)) -∗
     pointer_word (loop_limit a group) (source_at d width (length s)) -∗
     d ↦{q} native_units width s -∗ P -∗
     p ↦ native_units target s -∗ WPs Goto done_ {{ Q, Φ }}) -∗
    WPs Goto test {{ Q, Φ }}.
  Proof.
    intros Hw Htest Hstep.
    induction k as [|k IH] in d, p, s, Hw |- *.
    all: iIntros (Hsize Htail Hd Hfit) "Hi Ho Hz Hsrc Htail Hdst Hnext".
    all: iApply (wps_goto _ _ _ _ Htest); iNext.
    all: rewrite /native_test; wps_bind.
    all: iApply (wp_native_compare _ _ _ _ _ _ _ _ Htail with "Hi Hz Hsrc Htail");
      iIntros "Hi Hz Hsrc Htail".
    - change (length s = 0%nat) in Hsize. apply nil_length_inv in Hsize. subst s.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      change (length ([] : text)) with 0%nat. rewrite !source_at_zero.
      iApply ("Hnext" with "Hi Ho Hz Hsrc Htail"). by iApply native_room_empty.
    - have Hpos : 0 < character_count s.
      { unfold character_count. rewrite Hsize. destruct group; cbn [step_units]; lia. }
      rewrite (bool_decide_true (0 < character_count s)); last done.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_goto _ _ _ _ Hstep); iNext.
      destruct (ucs_prefix width group s k Hsize Hfit)
        as [block [rest [-> [Hblock [Hrest [Hfitblock Hfitrest]]]]]].
      apply Forall_app in Hw as [Hfront Hback].
      rewrite length_app -!source_at_add.
      rewrite length_app -source_at_add in Htail.
      iEval (rewrite native_split) in "Hsrc". iDestruct "Hsrc" as "[Hpart Hsrc]".
      iEval (rewrite native_rooms) in "Hdst". iDestruct "Hdst" as "[Hcell Hdst]".
      iApply (wps_native_step_fit _ _ _ _ _ _ _ _ _ _ _ Hfront Hblock Hd Hfitblock with "Hi Ho Hpart Hcell").
      iIntros "Hi Ho Hpart Hcell".
      iApply (IH _ _ _ Hback Hrest Htail (source_at_alignment _ _ _ Hd) Hfitrest
        with "Hi Ho Hz Hsrc Htail Hdst").
      iIntros "Hi Ho Hz Hsrc Htail Hdst".
      iApply ("Hnext" with "Hi Ho Hz [Hpart Hsrc] Htail [Hcell Hdst]").
      + rewrite native_split. by iFrame.
      + rewrite native_split. by iFrame.
  Qed.

  Lemma wps_native_loop a width target group test step done_ (Q : gmap string stmt)
      k d p q s (P : iProp Σ) Φ :
    units_widen width target ->
    Q !! test = Some (native_test a group step done_) ->
    Q !! step = Some (native_step a width target group (Goto test)) ->
    length s = (k * step_units group)%nat ->
    (P ⊢ alloc_alive_loc (source_at d width (length s))) ->
    has_layout_loc d (it_layout (unit_type width)) -> Forall (λ c, c ∈ unit_type width) s ->
    pointer_word (cv_iter a) d -∗ pointer_word (cv_out a) p -∗
    pointer_word (loop_limit a group) (source_at d width (length s)) -∗
    d ↦{q} native_units width s -∗ P -∗
    native_room p target (length s) -∗
    (pointer_word (cv_iter a) (source_at d width (length s)) -∗
     pointer_word (cv_out a) (source_at p target (length s)) -∗
     pointer_word (loop_limit a group) (source_at d width (length s)) -∗
     d ↦{q} native_units width s -∗ P -∗
     p ↦ native_units target s -∗ WPs Goto done_ {{ Q, Φ }}) -∗
    WPs Goto test {{ Q, Φ }}.
  Proof.
    intros Hw Htest Hstep Hsize Htail Hd Hfit.
    apply (wps_native_loop_fit a width target group test step done_ Q k d p q s);
      [exact (units_widen_forall _ _ _ Hw Hfit)|done|done|done|done|done|done].
  Qed.
End Native.

Section Loop.
  Context `{!refinedcG Σ}.
  Variable e : ucs_env.
  Variable f : ucs_frame.
  Variables byte group : bool.
  Let width := narrow_width byte.
  Let a := narrow_slots f byte.

  (* The tail always includes the real zero terminator. This discharges
     both allocation liveness obligations of the cursor comparison, even
     at the end of the scalar loop. *)
  Lemma wps_ucs_loop k d p q s tail Φ :
    length s = (k * step_units group)%nat -> length tail ≠ 0%nat ->
    has_layout_loc d (it_layout (unit_type width)) -> Forall (λ c, c ∈ unit_type width) s ->
    pointer_word (cv_iter a) d -∗ pointer_word (cv_out a) p -∗
    pointer_word (loop_limit a group) (source_at d width (length s)) -∗
    d ↦{q} native_units width s -∗ source_at d width (length s) ↦{q} tail -∗
    ucs_room p (length s) -∗
    (pointer_word (cv_iter a) (source_at d width (length s)) -∗
     pointer_word (cv_out a) (ucs_advance p (length s)) -∗
     pointer_word (loop_limit a group) (source_at d width (length s)) -∗
     d ↦{q} native_units width s -∗ source_at d width (length s) ↦{q} tail -∗
     p ↦ units UCS4 s -∗ WPs Goto (narrow_exit byte group) {{ ucs_blocks e f, ucs_post f Φ }}) -∗
    WPs Goto (narrow_test byte group) {{ ucs_blocks e f, ucs_post f Φ }}.
  Proof.
    intros Hsize Htail Hd Hfit.
    apply (wps_native_loop a width LongWidth group (narrow_test byte group)
      (narrow_body byte group) (narrow_exit byte group) _ k d p q s).
    - intros c. exact (unit_widens c width).
    - apply ucs_test_lookup.
    - apply ucs_step_lookup.
    - done.
    - iIntros "H". by iApply (heap_mapsto_alive with "H").
    - done.
    - done.
  Qed.
End Loop.
