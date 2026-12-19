From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ByteLoop MemCompareAccess.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.
  Context {A : Type}.
  Variable it : int_type.
  Variable encode : A -> val.
  Variable decode : A -> Z.

  Definition cmp_fits x := val_to_Z (encode x) it = Some (decode x) ∧ decode x ∈ i32.

  Lemma cmp_element_cons p i α x xs :
    val_to_Z (encode x) it = Some (decode x) ->
    cmp_address it p i ↦{α} flat_map encode (x :: xs) ⊣⊢
    cmp_address it p i ↦{α} encode x ∗ cmp_address it p (i+1) ↦{α} flat_map encode xs.
  Proof.
    intros Hv. rewrite /= heap_mapsto_app (val_to_Z_length _ _ _ Hv).
    rewrite /cmp_address /offset_loc shift_loc_assoc Z.mul_add_distr_l Z.mul_1_r. done.
  Qed.

  (* The suffix still contains exactly n-i elements. No address in the
     compared buffers is computed when the suffix is empty. *)
  Lemma wps_compare_elements a b l k p q nv n α β xs ys iv i (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    has_layout_loc l (it_layout u64) -> has_layout_loc k (it_layout u64) ->
    has_layout_loc p (it_layout it) -> has_layout_loc q (it_layout it) ->
    Forall cmp_fits xs -> Forall cmp_fits ys ->
    val_to_Z nv u64 = Some n -> val_to_Z iv u64 = Some i ->
    length xs = length ys -> i + Z.of_nat (length xs) = n ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ l ↦ nv -∗ k ↦ iv -∗
    cmp_address it p i ↦{α} flat_map encode xs -∗ cmp_address it q i ↦{β} flat_map encode ys -∗
    (a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ l ↦ nv -∗ k ↦|it_layout u64| -∗
      cmp_address it p i ↦{α} flat_map encode xs -∗ cmp_address it q i ↦{β} flat_map encode ys -∗
      Φ (i2v (compare_text (decode <$> xs) (decode <$> ys)) i32)) -∗
    WPs Goto "check" {{ cmp_unit_blocks it a b l k, Φ }}.
  Proof.
    intros Ha Hb Hl Hk Hp Hq Hxs Hys Hn. revert ys iv i Hys.
    induction xs as [|x xs IH]; intros ys iv i Hys Hi Hlen Htotal;
      iIntros "Ha Hb Hl Hk Hxs Hys Hnext"; copy_jump;
      iApply (wps_byte_bounds _ _ _ _ _ _ _ _ _ _ Hl Hk Hn Hi with "Hl Hk"); iIntros "Hl Hk".
    - destruct ys; last discriminate. simpl in Htotal.
      rewrite bool_decide_false; last lia. copy_jump. iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
      by iApply ("Hnext" with "Ha Hb Hl Hk Hxs Hys").
    - destruct ys as [|y ys]; first discriminate. simpl in Hlen, Htotal.
      rewrite bool_decide_true; last lia. copy_jump.
      inversion Hxs as [|? ? [Hu Hx] Hxs']; subst.
      inversion Hys as [|? ? [Hv Hy] Hys']; subst.
      iEval (rewrite (cmp_element_cons _ _ _ _ _ Hu)) in "Hxs".
      iEval (rewrite (cmp_element_cons _ _ _ _ _ Hv)) in "Hys".
      iEval (rewrite (cmp_element_cons _ _ _ _ _ Hu)
        (cmp_element_cons _ _ _ _ _ Hv)) in "Hnext".
      iDestruct "Hxs" as "[Hx Hxs]". iDestruct "Hys" as "[Hy Hys]".
      iApply (wps_cmp_less _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hk Hi Hp Hq Hu Hx Hv Hy
        with "Ha Hb Hk Hx Hy"). iIntros "Ha Hb Hk Hx Hy".
      destruct (decode x <? decode y).
      { copy_jump. iApply wps_return. iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
        by iApply ("Hnext" with "Ha Hb Hl Hk [$Hx $Hxs] [$Hy $Hys]"). }
      copy_jump.
      iApply (wps_cmp_less _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb Ha Hk Hi Hq Hp Hv Hy Hu Hx
        with "Hb Ha Hk Hy Hx"). iIntros "Hb Ha Hk Hy Hx".
      destruct (decode y <? decode x).
      { copy_jump. iApply wps_return. iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
        by iApply ("Hnext" with "Ha Hb Hl Hk [$Hx $Hxs] [$Hy $Hys]"). }
      copy_jump.
      have Hinc : i + 1 ∈ u64.
      { have [Hi' _] := val_to_Z_in_range _ _ _ Hi.
        have [_ Hn'] := val_to_Z_in_range _ _ _ Hn. split; lia. }
      iApply (wps_copy_increment _ _ _ _ _ _ Hk Hi Hinc with "Hk"). iIntros (v Hiv) "Hk".
      iApply (IH Hxs' ys v (i+1) Hys' Hiv ltac:(lia) ltac:(lia) with "Ha Hb Hl Hk Hxs Hys").
      iIntros "Ha Hb Hl Hk Hxs Hys".
      by iApply ("Hnext" with "Ha Hb Hl Hk [$Hx $Hxs] [$Hy $Hys]").
  Qed.
End Loop.
