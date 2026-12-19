From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import IntegerCell UnicodeClass UnicodeUnit UnicodeRecord
  UnicodeExtent UnicodeCells UnicodeBlank.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Units.
  Context `{!refinedcG Σ}.
  Implicit Types (s : text) (start : nat).

  Definition initialized_units p c start s :=
    ([∗ list] j ↦ ch ∈ s, unicode_cell p c (start+j)%nat (Some ch))%I.

  Lemma initialized_units_cons p c start ch s :
    initialized_units p c start (ch :: s) ⊣⊢
      integer_field (new_end p c (Z.of_nat start)) (unit_type (class_width c)) ch ∗
      initialized_units p c (S start) s.
  Proof.
    rewrite /initialized_units big_sepL_cons Nat.add_0_r. f_equiv; first done.
    apply big_sepL_proper. intros j x Hx. by rewrite Nat.add_succ_r.
  Qed.

  Definition readable_units p c start s raw :=
    (□ ∀ j ch, ⌜s !! j = Some ch⌝ -∗
      unit_loan (new_end p c (Z.of_nat start) ↦ raw) (new_start p c) (class_width c)
        (Z.of_nat (start+j)) ch)%I.

  (* The written bytes are allowed to carry the original character's
     provenance. Recombine them exactly and lend any one code unit. *)
  Lemma pack_initialized_units p c start s :
    loc_in_bounds (new_end p c (Z.of_nat start)) 0 -∗ initialized_units p c start s -∗
    ∃ raw, ⌜Z.of_nat (length raw) = (class_kind c * character_count s)%Z⌝ ∗
      new_end p c (Z.of_nat start) ↦ raw ∗
      readable_units p c start s raw ∗
      (new_end p c (Z.of_nat start) ↦ raw -∗ initialized_units p c start s).
  Proof.
    induction s as [|ch s IH] in start |- *.
    - iIntros "#Hbound _". iExists []. rewrite heap_mapsto_nil.
      iSplit; first by iPureIntro; rewrite /character_count /= Z.mul_0_r.
      iSplit; first done. iSplit; last first.
      { iIntros "_". by rewrite /initialized_units big_sepL_nil. }
      iIntros "!>" (j a Hlookup). by destruct j.
    - iIntros "_ Hcells". iEval (rewrite initialized_units_cons) in "Hcells".
      iDestruct "Hcells" as "[(%Hlayout & %v & %Hv & Hhead) Htail]".
      have Hlen : length v = ly_size (it_layout (unit_type (class_width c)))
        by exact (val_to_Z_length _ _ _ Hv).
      iPoseProof (heap_mapsto_loc_in_bounds with "Hhead") as "#Hbound".
      iEval (rewrite Hlen -(Nat.add_0_r (ly_size _)) -loc_in_bounds_split new_next) in "Hbound".
      iDestruct "Hbound" as "[_ #Hend]".
      iDestruct (IH (S start) with "Hend Htail") as
        (vs Hsize) "(Hraw & #Hloan & Hclose)".
      iExists (v ++ vs). iSplit.
      { iPureIntro. rewrite length_app Nat2Z.inj_add Hlen unit_length Hsize
          /character_count /= Nat2Z.inj_succ. ring. }
      rewrite heap_mapsto_app Hlen new_next. iFrame "Hhead Hraw". iSplitR "Hclose".
      + iIntros "!>" (j a Hlookup) "Hpacked".
        iEval (rewrite heap_mapsto_app Hlen new_next) in "Hpacked".
        iDestruct "Hpacked" as "[Hhead Hraw]". destruct j as [|j].
        * change (Some ch = Some a) in Hlookup. injection Hlookup as ->.
          rewrite Nat.add_0_r. iSplit; first done.
          iExists 1%Qp, v. iSplit; first done. iFrame "Hhead". iIntros "Hhead".
          rewrite heap_mapsto_app Hlen new_next. by iFrame.
        * rewrite Nat.add_succ_r.
          iDestruct ("Hloan" $! j a with "[] Hraw") as
            "(%Ha & %α & %w & %Hw & Hunit & Hback)"; first done.
          iSplit; first done. iExists α, w. iSplit; first done. iFrame "Hunit".
          iIntros "Hunit". rewrite heap_mapsto_app Hlen new_next.
          iFrame "Hhead". by iApply "Hback".
      + iIntros "[Hhead Hraw]". rewrite initialized_units_cons. iSplitL "Hhead"; last by iApply "Hclose".
        iSplit; first done. iExists v. by iFrame.
  Qed.
End Units.
