From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Frame UCS4Room UCS4Input UCS4Widen.

Local Open Scope Z_scope.

Definition ucs_group_stmt a width i count (next : stmt) :=
  fold_right (λ j s, ((ucs_at (cv_out a) LongWidth j) <-{IntOp u32}
    ucs_widen (ucs_at (cv_iter a) width j) width; s)%E)
    next (seq i count).

Section Group.
  Context `{!refinedcG Σ}.

  (* The unrolled body widens each unit in place at index i relative
     to the current pair of cursors. Neither cursor advances yet. *)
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
    induction s as [|c s IH] in i |- *.
    - iIntros (_ _ _) "Hi Ho Hd Hp Hnext". iApply ("Hnext" with "Hi Ho Hd").
      by iApply ucs_blank.
    - iIntros (Hcount Hd Hfit) "Hi Ho Hsrc Hdst Hnext".
      inversion Hfit as [|? ? Hc Hrest]; subst.
      change (length (c :: s)) with (S (length s)) in Hcount.
      have Hi : Z.of_nat i ∈ i32 by change (-2147483648 ≤ Z.of_nat i ≤ 2147483647); lia.
      have Hstep : (i + 1 = S i)%nat by lia.
      have Halign := source_at_alignment d width i Hd.
      have Hsrc : native_units width (c :: s) = native_units width ([c] ++ s) by done.
      have Hout : units UCS4 (c :: s) = units UCS4 ([c] ++ s) by done.
      have Hone : native_units width [c] = i2v c (unit_type width) by apply app_nil_r.
      have Hfour : units UCS4 [c] = i2v c u32 by apply app_nil_r.
      have Hlen : length (c :: s) = (1 + length s)%nat by done.
      iEval (rewrite Hsrc native_split Hone source_at_add Hstep) in "Hsrc".
      iEval (rewrite Hlen ucs_split ucs_advance_add Hstep ucs_word) in "Hdst".
      iDestruct "Hsrc" as "[Hc Htail]". iDestruct "Hdst" as "[Hcell Hroom]".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hc") as "#Hread".
      iAssert (loc_in_bounds (source_at p LongWidth i) 0) as "#Hwrite".
      { iDestruct "Hcell" as (v) "(_ & _ & Hv)". by iApply heap_mapsto_loc_in_bounds_0. }
      iApply (wps_ucs_widen _ _ _ _ _ _ _ _ c _ _ _ Halign Hc
        with "[] [] Hi Ho Hc Hcell").
      + by iApply (read_ucs_at _ _ _ _ Hi with "Hread").
      + by iApply (read_ucs_at _ _ _ _ Hi with "Hwrite").
      + iIntros "Hi Ho Hc Hout".
        iApply (IH (S i) ltac:(lia) Hd Hrest with "Hi Ho Htail Hroom").
        iIntros "Hi Ho Htail Houttail".
        iApply ("Hnext" with "Hi Ho [Hc Htail] [Hout Houttail]").
        * rewrite Hsrc native_split Hone source_at_add Hstep. by iFrame.
        * rewrite Hout ucs_join Hfour ucs_advance_add Hstep. by iFrame.
  Qed.
End Group.
