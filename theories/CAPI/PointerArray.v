From caesium Require Import proofmode.
From iris.bi.lib Require Import fractional.

(* A pointer array describes the storage, independently of the lifetime
   or ownership of its elements. An empty array admits a null base. *)
Section PointerArray.
  Context `{!refinedcG Σ}.

  Fixpoint pointer_array (p : loc) (q : Qp) (xs : list loc) : iProp Σ :=
    match xs with
    | [] => emp%I
    | x :: tail => (⌜has_layout_loc p void*⌝ ∗ p ↦{q} val_of_loc x ∗
        pointer_array (p offset{void*}ₗ 1) q tail)%I
    end.

  Lemma pointer_array_nil p q : pointer_array p q [] ⊣⊢ emp.
  Proof. done. Qed.

  Lemma pointer_array_cons p q x xs :
    pointer_array p q (x :: xs) ⊣⊢
      ⌜has_layout_loc p void*⌝ ∗ p ↦{q} val_of_loc x ∗
      pointer_array (p offset{void*}ₗ 1) q xs.
  Proof. done. Qed.

  Global Instance pointer_array_fractional p xs :
    Fractional (λ q, pointer_array p q xs).
  Proof.
    revert p. induction xs as [|x xs IH]; intros p q1 q2.
    - by rewrite !pointer_array_nil left_id.
    - rewrite !pointer_array_cons (IH _ q1 q2).
      iSplit.
      + iIntros "(%Hp & [H1 H2] & Hxs & Hys)". by iFrame.
      + iIntros "[(%Hp & H1 & Hxs) (_ & H2 & Hys)]".
        iCombine "H1 H2" as "H". by iFrame.
  Qed.

  Global Instance pointer_array_as_fractional p q xs :
    AsFractional (pointer_array p q xs) (λ r, pointer_array p r xs) q.
  Proof. split; [done|apply _]. Qed.

  Lemma pointer_array_app p q xs ys :
    pointer_array p q (xs ++ ys) ⊣⊢
    pointer_array p q xs ∗ pointer_array (p offset{void*}ₗ length xs) q ys.
  Proof.
    revert p. induction xs as [|x xs IH]; intros p.
    - rewrite /= offset_loc_0 left_id. done.
    - rewrite /= offset_loc_S IH. by rewrite !assoc.
  Qed.

  Lemma pointer_array_bounds p q xs :
    xs ≠ [] -> pointer_array p q xs -∗
    loc_in_bounds p (ly_size (void*) * length xs).
  Proof.
    revert p. induction xs as [|x xs IH]; intros p Hxs; first done.
    iIntros "(_ & Hx & Hxs)".
    iDestruct (heap_mapsto_loc_in_bounds with "Hx") as "#Hfirst".
    have Hlen : length (val_of_loc x) = ly_size (void*) by apply val_of_loc_n_length.
    rewrite Hlen. destruct xs as [|y ys].
    - rewrite /=. done.
    - rewrite length_cons -loc_in_bounds_split_mul_S. iFrame "Hfirst".
      rewrite -offset_loc_1. iApply (IH with "Hxs"). done.
  Qed.

  Lemma pointer_array_cell p q xs (i : nat) x :
    xs !! i = Some x -> pointer_array p q xs -∗
    ⌜has_layout_loc (p offset{void*}ₗ i) void*⌝ ∗
    (p offset{void*}ₗ i) ↦{q} val_of_loc x ∗
    (∀ y, (p offset{void*}ₗ i) ↦{q} val_of_loc y -∗ pointer_array p q (<[i:=y]> xs)).
  Proof.
    revert p i. induction xs as [|h xs IH]; intros p [|i] Hi; try discriminate.
    - injection Hi as ->. rewrite offset_loc_0. iIntros "(%Hp & $ & Hxs)".
      iSplit; first done. iIntros (y) "Hy". rewrite /=. by iFrame.
    - rewrite offset_loc_S. iIntros "(%Hp & Hh & Hxs)".
      iDestruct (IH _ _ Hi with "Hxs") as "($ & $ & Hback)".
      iIntros (y) "Hy". rewrite /=. iFrame "Hh". iSplit; first done.
      by iApply ("Hback" with "Hy").
  Qed.

  Lemma wp_pointer_array_read p q xs (i : nat) x (Φ : val -> iProp Σ) :
    xs !! i = Some x -> pointer_array p q xs -∗
    (pointer_array p q xs -∗ Φ (val_of_loc x)) -∗
    WP (use{PtrOp} (Val (p offset{void*}ₗ i)))%E {{ Φ }}.
  Proof.
    iIntros (Hi) "Hxs HΦ".
    iDestruct (pointer_array_cell _ _ _ _ _ Hi with "Hxs") as "(%Ha & Hx & Hback)".
    iApply (wp_deref with "Hx"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hx". rewrite mem_cast_id_loc.
    iDestruct ("Hback" with "Hx") as "Hxs". rewrite (list_insert_id _ _ _ Hi).
    by iApply "HΦ".
  Qed.
  Lemma wps_pointer_array_write p xs (i : nat) x (y : loc) s Q Φ :
    xs !! i = Some x -> pointer_array p 1 xs -∗
    (pointer_array p 1 (<[i:=y]> xs) -∗ WPs s {{ Q, Φ }}) -∗
    WPs (Val (p offset{void*}ₗ i) <-{PtrOp} Val y; s) {{ Q, Φ }}.
  Proof.
    iIntros (Hi) "Hxs Hnext".
    iDestruct (pointer_array_cell _ _ _ _ _ Hi with "Hxs") as "(%Ha & Hx & Hback)".
    iApply wps_assign; [by right|apply val_to_of_loc|].
    iModIntro. iSplit; first (iPureIntro; apply val_of_loc_n_length).
    iSplitL "Hx". { iExists (val_of_loc x). iFrame. eauto using val_of_loc_n_length. }
    iNext. iIntros "Hy !>". iApply "Hnext". by iApply ("Hback" with "Hy").
  Qed.
End PointerArray.
