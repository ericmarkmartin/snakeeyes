From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import BufferStorage UCS4Header.

Local Open Scope Z_scope.

Definition ucs_advance (p : loc) (n : nat) := p +ₗ (4 * Z.of_nat n).

Lemma ucs_advance_zero p : ucs_advance p 0 = p.
Proof. by rewrite /ucs_advance /= shift_loc_0. Qed.

Lemma ucs_advance_add p i j :
  ucs_advance (ucs_advance p i) j = ucs_advance p (i + j).
Proof.
  rewrite /ucs_advance shift_loc_assoc Nat2Z.inj_add Z.mul_add_distr_l. done.
Qed.

Lemma ucs_alignment p n :
  has_layout_loc p (it_layout u32) -> has_layout_loc (ucs_advance p n) (it_layout u32).
Proof.
  rewrite /has_layout_loc /aligned_to caesium_config.enforce_alignment_value.
  change ((4 | p.2) -> (4 | p.2 + 4 * n)).
  intros Hp. apply Z.divide_add_r; first done. apply Z.divide_factor_l.
Qed.

Lemma ucs_byte_count s : Z.of_nat (length (units UCS4 s)) = 4 * character_count s.
Proof. by rewrite units_length Nat2Z.inj_mul. Qed.

Lemma required_length s flag :
  character_count (required (bool_decide (flag ≠ 0)) s) = ucs_need (character_count s) flag.
Proof.
  rewrite /required /ucs_need /character_count /terminated.
  destruct (bool_decide (flag ≠ 0)); last done. by rewrite length_app Nat2Z.inj_add.
Qed.

Section Room.
  Context `{!refinedcG Σ}.

  Definition ucs_room p n :=
    (⌜has_layout_loc p (it_layout u32)⌝ ∗ byte_block p (4 * n))%I.

  Lemma ucs_blank p : ucs_room p 0 -∗ p ↦ units UCS4 [].
  Proof.
    iIntros "(_ & %v & %Hv & Hv)". apply nil_length_inv in Hv. by subst v.
  Qed.

  Lemma ucs_word p : ucs_room p 1 ⊣⊢ p ↦|it_layout u32|.
  Proof. by rewrite block_layout. Qed.

  Lemma ucs_split p m n :
    ucs_room p (m + n) ⊣⊢ ucs_room p m ∗ ucs_room (ucs_advance p m) n.
  Proof.
    rewrite /ucs_room (split_block p (4 * (m + n))%nat (4 * m)%nat ltac:(lia)).
    have -> : (4 * (m + n) - 4 * m = 4 * n)%nat by lia.
    rewrite Nat2Z.inj_mul.
    iSplit.
    - iIntros "(%Hp & Hm & Hn)". iFrame. iPureIntro. split; first done.
      by apply ucs_alignment.
    - by iIntros "((%Hp & $) & _ & $)".
  Qed.

  Lemma ucs_join p s t :
    p ↦ units UCS4 (s ++ t) ⊣⊢
    p ↦ units UCS4 s ∗ ucs_advance p (length s) ↦ units UCS4 t.
  Proof. by rewrite /units flat_map_app heap_mapsto_app ucs_byte_count. Qed.

  Lemma ucs_bound p n : ucs_room p n -∗ loc_in_bounds p (4 * n).
  Proof.
    iIntros "(_ & %v & %Hv & Hv)". rewrite -Hv. by iApply heap_mapsto_loc_in_bounds.
  Qed.

  Lemma ucs_target_test p cap old :
    target UCS4 p cap old [] -∗ wp_if_precond p.
  Proof.
    destruct old as [old|].
    - iIntros "[_ Hp]". iApply wp_if_precond_alloc. by iApply heap_mapsto_loc_in_bounds_0.
    - iIntros ([-> _]). iApply wp_if_precond_null.
  Qed.

  (* Only lend the prefix actually written. The saved suffix may contain
     arbitrary bytes, including uninitialized stack storage. *)
  Lemma ucs_target p cap old s :
    character_count s ≤ cap ->
    target UCS4 p cap (Some old) [] -∗
      ucs_room p (length s) ∗ (p ↦ units UCS4 s -∗ target UCS4 p cap (Some old) s).
  Proof.
    iIntros (Hfits) "[(%Hnz & %Hp & %Hcap & _) Hp]".
    have Hsize : (length (units UCS4 s) <= length old)%nat.
    { rewrite units_length. unfold character_count in Hfits. lia. }
    iAssert (p ↦ (take (length (units UCS4 s)) old ++ drop (length (units UCS4 s)) old))%I
      with "[Hp]" as "Hpair". { rewrite take_drop. done. }
    rewrite heap_mapsto_app. iDestruct "Hpair" as "[Hpre Hpost]".
    have Hpre : length (take (length (units UCS4 s)) old) = length (units UCS4 s)
      by rewrite length_take Nat.min_l.
    iSplitL "Hpre".
    - iSplit; first done. iExists (take (length (units UCS4 s)) old). iFrame.
      by rewrite Hpre units_length.
    - iIntros "Hpre". iSplit; first done. rewrite heap_mapsto_app.
      iEval (rewrite Hpre) in "Hpost". by iFrame.
  Qed.
End Room.
