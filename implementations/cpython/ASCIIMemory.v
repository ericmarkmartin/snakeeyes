From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix TruthDispatch.

Local Open Scope Z_scope.

Section Source.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (bs tail : list byte).

  (* Keep a loan of the unread source and a liveness witness for the
     whole allocation. The witness is still available at one past. *)
  Definition scan_view_at (q : Qp) R p bs :=
    (valid_pointer R p ∗
      □ (R -∗ p ↦{q} scan_bytes bs ∗ (p ↦{q} scan_bytes bs -∗ R)))%I.

  Definition scan_view R p bs := scan_view_at 1%Qp R p bs.

  Lemma scan_view_bytes_at q p bs :
    bs ≠ [] -> ⊢ scan_view_at q (p ↦{q} scan_bytes bs)%I p bs.
  Proof.
    intros Hne. iSplit.
    - iIntros "!> Hp". iDestruct (heap_mapsto_loc_in_bounds_0 with "Hp") as "#$".
      iApply (heap_mapsto_alive with "Hp"). by rewrite /scan_bytes length_fmap; destruct bs.
    - iIntros "!> $". by auto.
  Qed.

  Lemma scan_view_bytes p bs :
    bs ≠ [] -> ⊢ scan_view (p ↦ scan_bytes bs)%I p bs.
  Proof. exact (scan_view_bytes_at 1%Qp p bs). Qed.

  Lemma scan_view_bounds_at q R p bs :
    scan_view_at q R p bs -∗ R -∗ loc_in_bounds p (length bs).
  Proof.
    iIntros "[_ #Hview] HR". iDestruct ("Hview" with "HR") as "[Hp _]".
    iDestruct (heap_mapsto_loc_in_bounds with "Hp") as "#Hb".
    by rewrite /scan_bytes length_fmap.
  Qed.

  Lemma scan_view_bounds R p bs :
    scan_view R p bs -∗ R -∗ loc_in_bounds p (length bs).
  Proof. exact (scan_view_bounds_at 1%Qp R p bs). Qed.

  Lemma scan_end_bounds_at q R p bs :
    scan_view_at q R p bs -∗ R -∗ loc_in_bounds (p +ₗ scan_size bs) 0.
  Proof.
    iIntros "#Hview HR". iDestruct (scan_view_bounds_at with "Hview HR") as "#Hb".
    iApply (loc_in_bounds_offset with "Hb"); first done.
    all: simpl; unfold addr, scan_size; lia.
  Qed.

  Lemma scan_end_bounds R p bs :
    scan_view R p bs -∗ R -∗ loc_in_bounds (p +ₗ scan_size bs) 0.
  Proof. exact (scan_end_bounds_at 1%Qp R p bs). Qed.

  Lemma scan_view_app_at q R p bs tail :
    scan_view_at q R p (bs ++ tail) -∗
    scan_view_at q R p bs ∗ scan_view_at q R (p +ₗ scan_size bs) tail.
  Proof.
    iIntros "#[#Hvalid #Hview]". iSplit.
    - iFrame "Hvalid". iIntros "!> HR".
      iDestruct ("Hview" with "HR") as "[Hp Hclose]".
      rewrite /scan_bytes fmap_app heap_mapsto_app. iDestruct "Hp" as "[$ Htail]".
      iIntros "Hp". iApply "Hclose". by iFrame.
    - iSplit.
      + iIntros "!> HR". iAssert (loc_in_bounds (p +ₗ scan_size bs) 0) as "#$".
        { iDestruct ("Hview" with "HR") as "[Hp _]".
          rewrite /scan_bytes fmap_app heap_mapsto_app length_fmap.
          iDestruct "Hp" as "[_ Htail]". by iApply (heap_mapsto_loc_in_bounds_0 with "Htail"). }
        iDestruct ("Hvalid" with "HR") as "[_ Halive]".
        by iApply (alloc_alive_loc_mono with "Halive").
      + iIntros "!> HR". iDestruct ("Hview" with "HR") as "[Hp Hclose]".
        rewrite /scan_bytes fmap_app heap_mapsto_app length_fmap.
        iDestruct "Hp" as "[Hp $]". iIntros "Htail". iApply "Hclose". by iFrame.
  Qed.

  Lemma scan_view_app R p bs tail :
    scan_view R p (bs ++ tail) -∗
    scan_view R p bs ∗ scan_view R (p +ₗ scan_size bs) tail.
  Proof. exact (scan_view_app_at 1%Qp R p bs tail). Qed.

  (* The native guard computes cursor + 8 before comparing with end.
     Demand a bound only at aligned positions through the ASCII prefix.
     This also covers an aligned cursor exactly at the input end. *)
  Definition scan_guards p bs :=
    (□ ∀ i, ⌜0 ≤ i ≤ scanned bs ∧ word_aligned (p +ₗ i)⌝ -∗
      loc_in_bounds ((p +ₗ i) +ₗ 8) 0)%I.

  Lemma scan_guard_here p bs :
    word_aligned p -> scan_guards p bs -∗ loc_in_bounds (p +ₗ 8) 0.
  Proof.
    iIntros (Ha) "#H". iPoseProof ("H" $! 0) as "H0". rewrite shift_loc_0.
    iApply "H0". iPureIntro. have Hb := scanned_bound bs. split; [lia|done].
  Qed.

  Lemma scan_guards_app p bs tail :
    Forall (λ b, byte_val b < 128) bs ->
    scan_guards p (bs ++ tail) -∗ scan_guards (p +ₗ scan_size bs) tail.
  Proof.
    iIntros (Hall) "#H !>". iIntros (i [Hi Ha]). rewrite (shift_loc_assoc p).
    iApply "H". iPureIntro. rewrite scanned_app // -shift_loc_assoc.
    split; last done. unfold scan_size. lia.
  Qed.

  Lemma padded_scan p bs :
    loc_in_bounds p (length bs + 8)%nat -∗ scan_guards p bs.
  Proof.
    iIntros "#Hb !>" (i [Hi _]). have Hlen := scanned_bound bs.
    iApply (loc_in_bounds_offset with "Hb"); first done.
    all: simpl; unfold addr, scan_size in *; lia.
  Qed.

  (* An exact upper bound suffices too. For example, seven ASCII bytes
     followed by a NUL in an aligned allocation require only that NUL. *)
  Lemma block_scan p bs (n : nat) :
    8 * ((p.2 + scanned bs) / 8 + 1) ≤ p.2 + Z.of_nat n ->
    loc_in_bounds p n -∗ scan_guards p bs.
  Proof.
    iIntros (Hmax) "#Hb !>". iIntros (i [Hi Ha]).
    change ((p.2 + i) mod 8 = 0) in Ha.
    have Hq := Z.div_le_mono (p.2 + i) (p.2 + scanned bs) 8 ltac:(lia) ltac:(lia).
    iApply (loc_in_bounds_offset with "Hb"); first done.
    all: simpl; unfold addr in *; lia.
  Qed.
End Source.
