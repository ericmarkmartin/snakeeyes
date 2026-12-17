From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import ASCIIMask MemCompare ByteLoop MemCompareModel.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma cmp_cons x y xs ys :
  byte_order (x :: xs) (y :: ys) =
    if byte_val x <? byte_val y then -1 else
    if byte_val y <? byte_val x then 1 else byte_order xs ys.
Proof. done. Qed.

Lemma cmp_range xs ys : byte_order xs ys = -1 ∨ byte_order xs ys = 0 ∨ byte_order xs ys = 1.
Proof.
  induction xs as [|x xs IH] in ys |- *; destruct ys as [|y ys];
    [by right; left|by left|by right; right|].
  rewrite cmp_cons. destruct (byte_val x <? byte_val y); first by left.
  destruct (byte_val y <? byte_val x); first by right; right. by apply IH.
Qed.

Section Loop.
  Context `{!refinedcG Σ}.

  Lemma cmp_span_cons p i α x xs :
    byte_address p i ↦{α} scan_bytes (x :: xs) ⊣⊢
    byte_address p i ↦{α} [MByte x None] ∗ byte_address p (i+1) ↦{α} scan_bytes xs.
  Proof. by rewrite /scan_bytes fmap_cons heap_mapsto_cons byte_address_step. Qed.

  (* The suffix still contains exactly n-i bytes. No address in the
     compared buffers is computed when the suffix is empty. *)
  Lemma wps_memcmp_loop a b l k p q nv n α β xs ys iv i (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    has_layout_loc l (it_layout u64) -> has_layout_loc k (it_layout u64) ->
    val_to_Z nv u64 = Some n -> val_to_Z iv u64 = Some i ->
    length xs = length ys -> i + Z.of_nat (length xs) = n ->
    a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ l ↦ nv -∗ k ↦ iv -∗
    byte_address p i ↦{α} scan_bytes xs -∗ byte_address q i ↦{β} scan_bytes ys -∗
    (a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ l ↦ nv -∗ k ↦|it_layout u64| -∗
      byte_address p i ↦{α} scan_bytes xs -∗ byte_address q i ↦{β} scan_bytes ys -∗
      Φ (i2v (byte_order xs ys) i32)) -∗
    WPs Goto "check" {{ memcmp_blocks a b l k, Φ }}.
  Proof.
    intros Ha Hb Hl Hk Hn. revert ys iv i.
    induction xs as [|x xs IH]; intros ys iv i Hi Hlen Htotal;
      iIntros "Ha Hb Hl Hk Hxs Hys Hnext"; copy_jump;
      iApply (wps_byte_bounds _ _ _ _ _ _ _ _ _ _ Hl Hk Hn Hi with "Hl Hk"); iIntros "Hl Hk".
    - destruct ys; last discriminate. simpl in Htotal.
      rewrite bool_decide_false; last lia. copy_jump. iApply wps_return.
      iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
      by iApply ("Hnext" with "Ha Hb Hl Hk Hxs Hys").
    - destruct ys as [|y ys]; first discriminate. simpl in Hlen, Htotal.
      rewrite bool_decide_true; last lia. copy_jump.
      iEval (rewrite cmp_span_cons) in "Hxs".
      iEval (rewrite cmp_span_cons) in "Hys".
      iEval (rewrite !cmp_span_cons cmp_cons) in "Hnext".
      iDestruct "Hxs" as "[Hx Hxs]". iDestruct "Hys" as "[Hy Hys]".
      iApply (wps_cmp_before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hk Hi
        with "Ha Hb Hk Hx Hy"). iIntros "Ha Hb Hk Hx Hy".
      destruct (byte_val x <? byte_val y).
      { copy_jump. iApply wps_return. iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
        by iApply ("Hnext" with "Ha Hb Hl Hk [$Hx $Hxs] [$Hy $Hys]"). }
      copy_jump.
      iApply (wps_cmp_before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hb Ha Hk Hi
        with "Hb Ha Hk Hy Hx"). iIntros "Hb Ha Hk Hy Hx".
      destruct (byte_val y <? byte_val x).
      { copy_jump. iApply wps_return. iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
        by iApply ("Hnext" with "Ha Hb Hl Hk [$Hx $Hxs] [$Hy $Hys]"). }
      copy_jump.
      have Hinc : i + 1 ∈ u64.
      { have [Hi' _] := val_to_Z_in_range _ _ _ Hi.
        have [_ Hn'] := val_to_Z_in_range _ _ _ Hn. split; lia. }
      iApply (wps_copy_increment _ _ _ _ _ _ Hk Hi Hinc with "Hk"). iIntros (v Hv) "Hk".
      iApply (IH ys v (i+1) Hv ltac:(lia) ltac:(lia) with "Ha Hb Hl Hk Hxs Hys").
      iIntros "Ha Hb Hl Hk Hxs Hys".
      by iApply ("Hnext" with "Ha Hb Hl Hk [$Hx $Hxs] [$Hy $Hys]").
  Qed.
End Loop.
