From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Branch Stack StackPair PointerArray.
From SnakeEyes.CPython Require Import ListReverseCode ListReverseOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.


Lemma slice_short {A : Type} (xs : list A) :
  (length xs ≤ 1)%nat -> rev xs = xs.
Proof. destruct xs as [|x [|y xs]]; simpl; intuition lia. Qed.

Lemma slice_ends {A : Type} (xs : list A) :
  (1 < length xs)%nat -> ∃ x mid y, xs = x :: (mid ++ [y])%list.
Proof.
  destruct xs as [|x xs]; first (simpl; lia).
  rewrite -[xs](rev_involutive xs). destruct (rev xs) as [|y ys]; first (simpl; lia).
  intros _. by exists x, (rev ys), y.
Qed.

Section Loop.
  Context `{!refinedcG Σ}.

  (* At the crossing test the remaining interval may already be empty.
     Its allocation stays live through one of the completed swaps, even
     when the unprocessed array itself no longer contains a cell. *)
  Lemma wps_reverse_loop a b m (xs : list loc) (lo hi : loc) (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* ->
    hi = (lo offset{void*}ₗ (Z.of_nat (length xs) - 1)) ->
    loc_in_bounds lo 0 -∗ loc_in_bounds hi 0 -∗
    a ↦ val_of_loc lo -∗ b ↦ val_of_loc hi -∗ m ↦|void*| -∗
    (alloc_alive_loc lo ∧ (pointer_array lo 1 xs ∗ (pointer_array lo 1 (rev xs) -∗ Φ VOID))) -∗
    WPs Goto "#1" {{ reverse_blocks a b m,
      λ v, a ↦|void*| ∗ b ↦|void*| ∗ m ↦|void*| ∗ Φ v }}.
  Proof.
    intros Ha Hb. remember (length xs) as n. revert xs lo hi Heqn.
    induction n as [n IH] using lt_wf_ind. intros xs lo hi Hn Hhi.
    iIntros "#Blo #Bhi Ha Hb Hm Harray".
    have Hprov : lo.1 = hi.1 by subst hi.
    iApply (wps_slice_test _ _ _ _ _ _ Ha Hb Hprov with "Blo Bhi Ha Hb").
    iSplit. { iDestruct "Harray" as "[$ _]". }
    iIntros "Ha Hb". iDestruct "Harray" as "[_ [Harray HΦ]]".
    have Hlt : lo.2 < hi.2 ↔ (1 < length xs)%nat.
    { subst hi. unfold offset_loc, shift_loc. cbn [fst snd].
      change (ly_size (void*)) with 8%nat. unfold addr. lia. }
    destruct (decide (1 < length xs)%nat) as [Hlong|Hshort]; last first.
    { rewrite bool_decide_false; last tauto.
      iApply wps_goto; first done. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iFrame. rewrite (slice_short xs ltac:(lia)). by iApply "HΦ". }
    rewrite bool_decide_true; last tauto.
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    iPoseProof (pointer_array_bounds _ _ xs ltac:(intros ->; simpl in Hlong; lia)
      with "Harray") as "#Barray".
    iPoseProof (slice_bound _ (length xs) 1 ltac:(lia) with "Barray") as "#Binc".
    iAssert (loc_in_bounds (hi offset{void*}ₗ (-1)) 0) as "#Bdec".
    { rewrite Hhi offset_loc_offset_loc. iApply (slice_bound with "Barray"). lia. }
    destruct (slice_ends xs Hlong) as (x & mid & y & ->).
    rewrite length_cons length_app in Hn, Hhi. cbn [length] in Hn, Hhi.
    have Hend : (lo offset{void*}ₗ 1 offset{void*}ₗ length mid) = hi.
    { rewrite Hhi offset_loc_offset_loc. f_equal. lia. }
    iEval (rewrite pointer_array_cons pointer_array_app Hend) in "Harray".
    iDestruct "Harray" as "(%Hlo & Hx & Hmid & %Hlast & Hy & _)".
    iApply (wps_slice_swap _ _ _ _ _ _ _ _ _ _ Ha Hb Hlo Hlast with "Ha Hb Hm Hx Hy").
    iIntros "Ha Hb Hm Hy Hx".
    iApply (wps_slice_inc _ _ _ _ _ Ha with "Binc Ha"). iIntros "Ha".
    iApply (wps_slice_dec _ _ _ _ _ Hb with "Bdec Hb"). iIntros "Hb".
    iApply (IH (length mid) ltac:(lia) mid _ _ eq_refl with "Binc Bdec Ha Hb Hm").
    { rewrite Hhi !offset_loc_offset_loc. f_equal. lia. }
    iSplit.
    { iApply (alloc_alive_loc_mono lo); first done.
      iApply (heap_mapsto_alive with "Hy"). rewrite val_of_loc_n_length. done. }
    iFrame "Hmid". iIntros "Hmid". iApply "HΦ".
    cbn [rev]. rewrite rev_app_distr /= pointer_array_app length_rev Hend. by iFrame.
  Qed.

  (* CPython decrements the end pointer unconditionally on entry. The
     public list operation checks the length before reaching this code. *)
  Theorem wp_reverse_slice api base xs :
    xs ≠ [] -> fntbl_entry api impl_reverse_slice -∗ pointer_array base 1 xs -∗
    WP call_pair api base (base offset{void*}ₗ length xs)
      {{ v, ⌜v = VOID⌝ ∗ pointer_array base 1 (rev xs) }}.
  Proof.
    iIntros (Hxs) "#Hfn Harray".
    iPoseProof (pointer_array_bounds _ _ xs Hxs with "Harray") as "#Barray".
    iPoseProof (slice_bound _ (length xs) 0 ltac:(lia) with "Barray") as "#Blo".
    iEval (rewrite offset_loc_0) in "Blo".
    have Hlen : (0 < length xs)%nat by destruct xs; simpl in *; [done|lia].
    iPoseProof (slice_bound _ (length xs) (length xs + -1) ltac:(lia) with "Barray") as "#Bhi".
    iEval (rewrite -offset_loc_offset_loc) in "Bhi".
    iApply (wp_pair_local (void*) "lo" "hi" "t" with "Hfn"); try done.
    iIntros (a b m Ha Hb) "Ha Hb Hm".
    iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
    iApply (wps_slice_dec _ _ _ _ _ Hb with "Bhi Hb"). iIntros "Hb".
    iApply (wps_reverse_loop _ _ _ xs _ _ _ Ha Hb with "Blo Bhi Ha Hb Hm").
    { by rewrite offset_loc_offset_loc. }
    iSplit.
    { destruct xs; first done. iDestruct "Harray" as "(_ & Hx & _)".
      iApply (heap_mapsto_alive with "Hx"). rewrite val_of_loc_n_length. done. }
    iFrame. by iIntros "$".
  Qed.
End Loop.
