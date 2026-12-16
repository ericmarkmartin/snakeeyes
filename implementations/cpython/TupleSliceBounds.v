From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields Payload GCMalloc IndexBounds TupleSliceFrame.
Require SnakeEyes.CPython.TupleSliceCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition cut_lower (i : Z) := Z.max 0 i.
Definition cut_upper (n i j : Z) := Z.max (cut_lower i) (Z.min j n).

Section Bounds.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Lemma wps_cut_lower e f p iv jv i Φ :
    bounds_layout f -> val_to_Z iv i64 = Some i ->
    bounds_cells f p iv jv -∗
    (∀ v, ⌜val_to_Z v i64 = Some (cut_lower i)⌝ -∗ bounds_cells f p v jv -∗
      WPs Goto "#1" {{ cut_blocks e f, Φ }}) -∗
    WPs Goto "#0" {{ cut_blocks e f, Φ }}.
  Proof.
    iIntros ([_ [Hb _]] Hi) "(Ha & Hb & Hc) Hnext".
    iPoseProof (read_negative_index _ _ _ Hb Hi) as "#Hnegative".
    cut_jump. wps_bind. iApply ("Hnegative" with "Hb"). iIntros (v Hv) "Hb".
    rewrite /cut_lower. destruct (decide (i < 0)) as [Hneg|Hpos].
    - rewrite bool_decide_true in Hv; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done. cut_jump. wps_bind.
      iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
      iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
      iApply (wps_store _ _ _ (IntOp i64) with "Hb"); first done. iIntros (_) "Hb".
      rewrite Z.max_l; last lia. by iApply ("Hnext" with "[] [$Ha $Hb $Hc]").
    - rewrite bool_decide_false in Hv; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. cut_jump.
      rewrite Z.max_r; last lia. by iApply ("Hnext" with "[] [$Ha $Hb $Hc]").
  Qed.

  Lemma wps_cut_limit e f p iv jv j n Φ :
    bounds_layout f -> val_to_Z jv i64 = Some j ->
    fntbl_entry (cut_size e) TupleSliceCode.impl_Py_SIZE -∗
    var_size p n -∗ bounds_cells f p iv jv -∗
    (∀ v, ⌜val_to_Z v i64 = Some (Z.min j n)⌝ -∗ var_size p n -∗ bounds_cells f p iv v -∗
      WPs Goto "#2" {{ cut_blocks e f, Φ }}) -∗
    WPs Goto "#1" {{ cut_blocks e f, Φ }}.
  Proof.
    iIntros ([Ha [_ Hc]] Hj) "Hsize Hn (Ha & Hb & Hc) Hnext".
    iPoseProof (read_Py_SIZE _ p n with "Hsize") as "#Hlen".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hlen") as "#Hcall".
    cut_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hj with "Hc"). iIntros "Hc".
    iApply wp_right_operand. iApply ("Hcall" with "[$Ha $Hn]"). iIntros (u Hu) "[Ha Hn]".
    iApply (wp_int_gt _ _ _ j n); [done|done|]. iNext. case_bool_decide as Hgt.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. cut_jump. wps_bind.
      iApply ("Hcall" with "[$Ha $Hn]"). iIntros (v Hv) "[Ha Hn]".
      iPoseProof (forget_int _ _ _ _ Hc Hj with "Hc") as "Hc".
      iApply (wps_store _ _ _ (IntOp i64) with "Hc"); first exact (val_to_Z_length _ _ _ Hv).
      iIntros (_) "Hc". rewrite Z.min_r; last lia.
      by iApply ("Hnext" with "[] Hn [$Ha $Hb $Hc]").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. cut_jump.
      rewrite Z.min_l; last lia. by iApply ("Hnext" with "[] Hn [$Ha $Hb $Hc]").
  Qed.

  Lemma wps_cut_order e f p iv jv i j Φ :
    bounds_layout f -> val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    bounds_cells f p iv jv -∗
    (∀ v, ⌜val_to_Z v i64 = Some (Z.max i j)⌝ -∗ bounds_cells f p iv v -∗
      WPs Goto "#3" {{ cut_blocks e f, Φ }}) -∗
    WPs Goto "#2" {{ cut_blocks e f, Φ }}.
  Proof.
    iIntros ([_ [Hb Hc]] Hi Hj) "(Ha & Hb & Hc) Hnext".
    cut_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hc Hj with "Hc"). iIntros "Hc".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply (wp_int_lt _ _ _ j i); [done|done|]. iNext. case_bool_decide as Hlt.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. cut_jump. wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
      iPoseProof (forget_int _ _ _ _ Hc Hj with "Hc") as "Hc".
      iApply (wps_store _ _ _ (IntOp i64) with "Hc"); first exact (val_to_Z_length _ _ _ Hi).
      iIntros (_) "Hc". rewrite Z.max_l; last lia.
      by iApply ("Hnext" with "[] [$Ha $Hb $Hc]").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. cut_jump.
      rewrite Z.max_r; last lia. by iApply ("Hnext" with "[] [$Ha $Hb $Hc]").
  Qed.

  (* CPython raises a too-small stop to the already normalized start.
     A start greater than the length survives these three blocks. *)
  Lemma wps_cut_bounds e f p iv jv i j n Φ :
    bounds_layout f -> val_to_Z iv i64 = Some i -> val_to_Z jv i64 = Some j ->
    fntbl_entry (cut_size e) TupleSliceCode.impl_Py_SIZE -∗
    var_size p n -∗ bounds_cells f p iv jv -∗
    (∀ lo hi, ⌜val_to_Z lo i64 = Some (cut_lower i)⌝ -∗
      ⌜val_to_Z hi i64 = Some (cut_upper n i j)⌝ -∗ var_size p n -∗ bounds_cells f p lo hi -∗
      WPs Goto "#3" {{ cut_blocks e f, Φ }}) -∗
    WPs Goto "#0" {{ cut_blocks e f, Φ }}.
  Proof.
    iIntros (Hf Hi Hj) "Hsize Hn Hcells Hnext".
    iApply (wps_cut_lower _ _ _ _ _ _ _ Hf Hi with "Hcells"). iIntros (lo Hlo) "Hcells".
    iApply (wps_cut_limit _ _ _ _ _ _ _ _ Hf Hj with "Hsize Hn Hcells").
    iIntros (limit Hlimit) "Hn Hcells".
    iApply (wps_cut_order _ _ _ _ _ _ _ _ Hf Hlo Hlimit with "Hcells").
    iIntros (hi Hhi) "Hcells". by iApply ("Hnext" with "[] [] Hn Hcells").
  Qed.
End Bounds.
