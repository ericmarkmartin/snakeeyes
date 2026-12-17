From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import ASCIIPrefix UnicodeUnit UnicodeClass UnicodeJoinSource
  UnicodeJoinText UnicodeSliceRoute UnicodeSliceSpan UnicodeByteBound UnicodeBytePeak
  UnicodeUnitChecks.
Require SnakeEyes.CPython.UnicodeUnitsCode.

Local Open Scope Z_scope.

Definition us_available (s : text) i := (length s - Z.to_nat i)%nat.

Lemma us_padded p s i j bs :
  byte_val <$> bs = ul_slice s i j ->
  ub_room p bs (us_available s i + 8).
Proof.
  intros Heq. right. have Hle : (length bs ≤ us_available s i)%nat.
  { apply (f_equal (@length Z)) in Heq.
    rewrite length_fmap /ul_slice length_take length_drop in Heq.
    rewrite /us_available. lia. }
  rewrite /scanned /scan_size. have := scan_prefix_bound bs. lia.
Qed.

Section Source.
  Context `{!refinedcG Σ}.

  (* Retain the stronger bound of the original string. If its unread
     suffix suffices, only a function-table entry is needed. *)
  Definition us_guard api p x s i j :=
    match class_width (ui_class x) with
    | ByteWidth =>
        (⌜1 < character_count (ul_slice s i j)⌝ -∗ ∀ bs,
          ⌜byte_val <$> bs = ul_slice s i j⌝ -∗
          ⌜¬ ub_room (ul_start p x i) bs (us_available s i)⌝ -∗
          ub_checked api (ul_start p x i) (ui_share x) bs)%I
    | _ => True%I
    end.

  Lemma us_available_bound p x s i extra :
    class_width (ui_class x) = ByteWidth -> 0 ≤ i < character_count s ->
    loc_in_bounds (ui_payload p x) (length s + extra) -∗
    loc_in_bounds (ul_start p x i) (us_available s i + extra).
  Proof.
    iIntros (Hbyte Hi) "Hb". iApply (loc_in_bounds_offset with "Hb"); first done.
    all: rewrite /ul_start /class_kind Hbyte /us_available; simpl; unfold addr;
      rewrite /character_count in Hi; lia.
  Qed.

  Lemma us_guard_extra api p x s i j extra :
    class_width (ui_class x) = ByteWidth -> 0 ≤ i < character_count s ->
    (∀ bs, byte_val <$> bs = ul_slice s i j ->
      ub_room (ul_start p x i) bs (us_available s i + extra)) ->
    fntbl_entry api UnicodeUnitsCode.impl_ucs1lib_find_max_char -∗
    loc_in_bounds (ui_payload p x) (length s + extra) -∗ us_guard api p x s i j.
  Proof.
    intros Hbyte Hi Hextra. rewrite /us_guard Hbyte.
    iIntros "Hfn Hb" (_ bs Heq _).
    iApply (ub_checked_bound _ _ _ _ _ (Hextra _ Heq) with "Hfn").
    by iApply (us_available_bound _ _ _ _ _ Hbyte Hi with "Hb").
  Qed.

  Lemma us_guard_padded api p x s i j :
    class_width (ui_class x) = ByteWidth -> 0 ≤ i < character_count s ->
    fntbl_entry api UnicodeUnitsCode.impl_ucs1lib_find_max_char -∗
    loc_in_bounds (ui_payload p x) (length s + 8) -∗ us_guard api p x s i j.
  Proof.
    intros Hbyte Hi. by apply (us_guard_extra _ _ _ _ _ _ _ Hbyte Hi (us_padded _ _ _ _)).
  Qed.

  Lemma us_checks_source api p x s i j :
    uj_text x s -> 0 ≤ i < character_count s ->
    fntbl_entry api (us_scanner (class_width (ui_class x))) -∗
    loc_in_bounds (ui_payload p x) (length (ui_bytes x)) -∗ us_guard api p x s i j -∗
    us_checks api (class_width (ui_class x)) (ul_start p x i) (ui_share x) (ul_slice s i j).
  Proof.
    iIntros ([_ [_ Hbytes]] Hi) "Hfn Hb Hguard". iIntros (Hn).
    iEval (rewrite /us_guard) in "Hguard". destruct (class_width (ui_class x)) eqn:Hwidth;
      try done.
    iIntros (bs Heq). destruct (decide (ub_room (ul_start p x i) bs (us_available s i))) as [Hok|Hbad].
    - have Hlen : length (ui_bytes x) = length s.
      { apply Nat2Z.inj. rewrite Hbytes ul_byte_count /class_kind Hwidth /character_count.
        by rewrite /unit_kind Z.mul_1_l. }
      iApply (ub_checked_bound _ _ _ _ _ Hok with "Hfn").
      iPoseProof (us_available_bound p x s i 0 Hwidth Hi) as "Htail".
      iEval (rewrite !Nat.add_0_r -Hlen) in "Htail". by iApply "Htail".
    - by iApply ("Hguard" with "[] [] []").
  Qed.
End Source.
