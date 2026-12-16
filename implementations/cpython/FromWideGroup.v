From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import ReserveCells UnicodeUnit UCS4Frame UCS4Room UCS4Input
  UCS4Widen FromWideClass FromWideRoom.

Local Open Scope Z_scope.

Definition fw_narrow (addr : expr) width := convert_unit (unit_type width) addr i32.

Definition fw_group a width i count (next : stmt) :=
  fold_right (λ j s, ((ucs_at (cv_out a) width j) <-{IntOp (unit_type width)}
    fw_narrow (ucs_at (cv_iter a) LongWidth j) width; s)%E)
    next (seq i count).

Section Group.
  Context `{!refinedcG Σ}.

  (* Every conversion is exact because the previous scan selected a
     width that represents all input units. Neither cursor advances
     until the four stores in this basic block have completed. *)
  Lemma wps_fw_group a width p d q i s next Q Φ :
    (i + length s <= 4)%nat ->
    has_layout_loc p (it_layout i32) -> Forall (fw_fit width) s ->
    pointer_word (cv_iter a) p -∗ pointer_word (cv_out a) d -∗
    ucs_advance p i ↦{q} units Wide s -∗
    native_room (source_at d width i) width (length s) -∗
    (pointer_word (cv_iter a) p -∗ pointer_word (cv_out a) d -∗
      ucs_advance p i ↦{q} units Wide s -∗
      source_at d width i ↦ native_units width s -∗ WPs next {{ Q, Φ }}) -∗
    WPs fw_group a width i (length s) next {{ Q, Φ }}.
  Proof.
    induction s as [|c s IH] in i |- *.
    - iIntros (_ _ _) "Hi Ho Hp Hd Hnext". iApply ("Hnext" with "Hi Ho Hp").
      by iApply native_room_empty.
    - iIntros (Hcount Hp Hfit) "Hi Ho Hsrc Hdst Hnext".
      inversion Hfit as [|? ? [Hc Hto] Hrest]; subst.
      change (length (c :: s)) with (S (length s)) in Hcount.
      have Hi : Z.of_nat i ∈ i32 by change (-2147483648 ≤ Z.of_nat i ≤ 2147483647); lia.
      have Hstep : (i + 1 = S i)%nat by lia.
      have Halign : has_layout_loc (ucs_advance p i) (it_layout i32) by apply ucs_alignment.
      have Hsrc : units Wide (c :: s) = units Wide ([c] ++ s) by done.
      have Hout : native_units width (c :: s) = native_units width ([c] ++ s) by done.
      have Hfour : units Wide [c] = i2v c i32 by apply app_nil_r.
      have Hone : native_units width [c] = i2v c (unit_type width) by apply app_nil_r.
      have Hlen : length (c :: s) = (1 + length s)%nat by done.
      iEval (rewrite Hsrc wide_split Hfour ucs_advance_add Hstep) in "Hsrc".
      iEval (rewrite Hlen native_rooms source_at_add Hstep native_room_one) in "Hdst".
      iDestruct "Hsrc" as "[Hc Htail]". iDestruct "Hdst" as "[Hcell Hroom]".
      iAssert (loc_in_bounds (source_at p LongWidth i) 0) as "#Hread".
      { by iApply (heap_mapsto_loc_in_bounds_0 with "Hc"). }
      iAssert (loc_in_bounds (source_at d width i) 0) as "#Hwrite".
      { iDestruct "Hcell" as (v) "(_ & _ & Hv)". by iApply heap_mapsto_loc_in_bounds_0. }
      iApply (wps_unit_convert _ _ _ _ _ _ _ _ _ c _ _ _ Halign Hc Hto
        with "[] [] Hi Ho Hc Hcell").
      + by iApply (read_ucs_at _ _ _ _ Hi with "Hread").
      + by iApply (read_ucs_at _ _ _ _ Hi with "Hwrite").
      + iIntros "Hi Ho Hc Hout".
        iApply (IH (S i) ltac:(lia) Hp Hrest with "Hi Ho Htail Hroom").
        iIntros "Hi Ho Htail Houttail".
        iApply ("Hnext" with "Hi Ho [Hc Htail] [Hout Houttail]").
        * rewrite Hsrc wide_split Hfour ucs_advance_add Hstep. by iFrame.
        * rewrite Hout native_split Hone source_at_add Hstep. by iFrame.
  Qed.
End Group.
