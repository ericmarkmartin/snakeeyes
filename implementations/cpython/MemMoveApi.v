From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch IntBranch.
From SnakeEyes.CPython Require Import MemCopyModel MemMoveModel MemMoveForward MemMoveBackward.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Open Scope list_scope.

Definition move_pointer (left : bool) p (gap : val) :=
  if left then p else p +ₗ length gap.
Definition move_span (left : bool) (bytes gap : val) :=
  if left then gap ++ bytes else bytes ++ gap.

Section Memmove.
  Context `{!refinedcG Σ}.

  Definition moved left p bytes (gap : val) : iProp Σ :=
    (∃ free, ⌜length free = length gap⌝ ∗ p ↦ move_span (negb left) bytes free)%I.

  Lemma wps_move_span a b l k p dst src left nv bytes gap (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* -> has_layout_loc l (it_layout u64) ->
    val_to_Z nv u64 = Some (Z.of_nat (length bytes)) -> (0 < length gap)%nat ->
    dst = move_pointer left p gap -> src = move_pointer (negb left) p gap ->
    a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗ l ↦ nv -∗ k ↦|it_layout u64| -∗
    p ↦ move_span left bytes gap -∗
    (a ↦ val_of_loc dst -∗ b ↦ val_of_loc src -∗ l ↦ nv -∗ k ↦|it_layout u64| -∗
      moved left p bytes gap -∗ Φ (val_of_loc dst)) -∗
    WPs Goto "direction" {{ memmove_blocks a b l k, Φ }}.
  Proof.
    iIntros (Ha Hb Hl Hn Hgap Hd Hs) "Ha Hb Hl Hk Hmem Hnext".
    have Hlen : length (move_span left bytes gap) = (length bytes + length gap)%nat.
    { destruct left; rewrite /move_span length_app; lia. }
    have Hprov : dst.1 = src.1 by rewrite Hd Hs; destruct left.
    iPoseProof (heap_mapsto_loc_in_bounds with "Hmem") as "#B".
    iApply (wps_direction a b l k _ _ _ Ha Hb Hprov with "[] [] Ha Hb").
    - iApply (loc_in_bounds_offset with "B"); rewrite ?Hlen Hd; destruct left; simpl; unfold addr; first [done|lia].
    - iApply (loc_in_bounds_offset with "B"); rewrite ?Hlen Hs; destruct left; simpl; unfold addr; first [done|lia].
    - iSplit.
      { iApply (alloc_alive_loc_mono p); first by rewrite Hd; destruct left.
        iApply (heap_mapsto_alive with "Hmem"). lia. }
      iIntros "Ha Hb". subst dst src. destruct left; simpl.
      + rewrite bool_decide_true; last lia. move_jump.
        iApply (wps_store _ _ _ (IntOp u64) with "Hk"); first done. iIntros (Hk) "Hk".
        iApply (wps_move_forward a b l k p (p +ₗ length gap) nv _ bytes gap (i2v 0 u64) 0 _
          Ha Hb Hl Hk Hn ltac:(done) Hgap eq_refl ltac:(lia) with "Ha Hb Hl Hk [Hmem]").
        { by rewrite /byte_address offset_loc_0. }
        iIntros (tail Htail) "Ha Hb Hl Hk Hmem".
        iApply ("Hnext" with "Ha Hb Hl Hk [Hmem]"). iExists tail.
        iEval (rewrite /byte_address offset_loc_0) in "Hmem". by iFrame.
      + rewrite bool_decide_false; last lia. move_jump. wps_bind.
        iApply (wp_int_local _ _ _ _ _ Hl Hn with "Hl"). iIntros "Hl".
        iApply (wps_store _ _ _ (IntOp u64) with "Hk"); first exact (val_to_Z_length _ _ _ Hn).
        iIntros (Hk) "Hk".
        iApply (wps_move_backward a b l k (p +ₗ length gap) p nv bytes gap nv _ Ha Hb Hl Hk
          Hn Hgap eq_refl with "Ha Hb Hl Hk Hmem").
        iIntros (head Hhead) "Ha Hb Hl Hk Hmem".
        iApply ("Hnext" with "Ha Hb Hl Hk [Hmem]"). iExists head. by iFrame.
  Qed.

  (* The span includes the unmodified side of the old array. It may be
     shorter than, equal to, or longer than the number of displaced bytes.
     In particular both directions cover a zero-byte move at the end. *)
  Theorem wp_memmove_bytes api dst src nv left p bytes gap :
    val_to_Z nv u64 = Some (Z.of_nat (length bytes)) -> (0 < length gap)%nat ->
    dst = move_pointer left p gap -> src = move_pointer (negb left) p gap ->
    fntbl_entry api memmove_body -∗ p ↦ move_span left bytes gap -∗
    WP Call (Val api) [Val dst; Val src; Val nv] {{ r,
      ⌜r = val_of_loc dst⌝ ∗ moved left p bytes gap }}.
  Proof.
    iIntros (Hn Hgap Hd Hs) "Hentry Hmem".
    iApply (wp_call (val_of_loc api) [val_of_loc dst; val_of_loc src; nv] with "Hentry").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length).
      constructor; [exact (val_to_Z_length _ _ _ Hn)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst args.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst tail.
      inversion Hrest as [|l ? lastarg ? Hl Hend]; subst rest. inversion Hend; subst lastarg.
      iDestruct (big_sepL2_length with "Hlocals") as %Hsize.
      destruct locals as [|k [|? ?]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hl & _)". iDestruct "Hlocals" as "[Hk _]".
      iExists (λ r, (a ↦|void*| ∗ b ↦|void*| ∗ l ↦|it_layout u64| ∗ k ↦|it_layout u64| ∗
        ⌜r = val_of_loc dst⌝ ∗ moved left p bytes gap)%I).
      iSplitL; last first.
      { iIntros (r) "(Ha & Hb & Hl & Hk & Hpost)". simpl. by iFrame. }
      iApply (wps_move_span _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hl Hn Hgap Hd Hs
        with "Ha Hb Hl Hk Hmem").
      iIntros "Ha Hb Hl Hk Hpost".
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_int _ _ _ _ Hl Hn with "Hl") as "Hl". by iFrame.
  Qed.
End Memmove.
