From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.CAPI Require Import Binary Reference StringMutation.
From SnakeEyes.CPython Require Import ReserveCells Release ReleaseCode BytesConcatFrame
  BytesConcatEntry.

Section Missing.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Definition bc_release e :=
    (∃ dealloc check, fntbl_entry (bc_dec e) (impl_Py_DECREF dealloc check) ∗
       fntbl_entry check impl_snakeeyes_immortal_bit ∗
       release_counts runtime owned (release model) dealloc)%I.

  Lemma bc_none pv :
    pointer_word pv NULL_loc ⊣⊢ strong_slot owned pv None.
  Proof.
    iSplit.
    - iIntros "[Hlayout Hp]". iExists NULL_loc. iFrame. iPureIntro. apply val_to_of_loc.
    - iIntros "(%q & %Hlayout & Hp & %Hv)".
      rewrite val_to_of_loc in Hv. injection Hv as ->. by iFrame.
  Qed.

  (* No buffer or allocator contract on these paths. With two NULLs the
     initial guard wins. The pre-existing exception is preserved even
     when the old left reference triggers finalization. *)
  Lemma wp_bc_missing api e pv q left w err :
    left = None ∨ q = NULL_loc ->
    fntbl_entry api (bc_body e) -∗ bc_release e -∗
    strong_slot owned pv left -∗ runtime w err -∗
    WP call_pair api pv q {{ _, ∃ after, ⌜Runtime.StringMutation.drop model left err w after⌝ ∗
      strong_slot owned pv None ∗ runtime after err }}.
  Proof.
    iIntros (Hcase) "Hfn Hrelease Hp Hw". destruct left as [x|].
    - destruct Hcase as [Hcase| ->]; first discriminate.
      iDestruct "Hp" as (r Hr) "[Hr Howned]".
      iDestruct "Howned" as (p [Hv Hnz]) "Howned".
      rewrite val_to_of_loc in Hv. injection Hv as <-.
      iDestruct "Hrelease" as (dealloc check) "(Hdec & Htest & #Hcounts)".
      iPoseProof ("Hcounts" $! r x w err with "[] Howned Hw") as "Hrel"; first done.
      iAssert (loc_in_bounds r 0) as "#Hbounds".
      { iDestruct "Hrel" as (n k _) "[[#Hb _] _]".
        iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iApply (wp_bc_null_right with "Hfn [$Hr] Hbounds"); first done.
      iIntros "Hslot". iPoseProof (release_nonnull with "Hdec Htest Hrel") as "Hdo".
      iApply (wp_wand with "Hdo").
      iIntros (v) "(%after & %Hdrop & Hw)". iExists after.
      rewrite -bc_none. by iFrame.
    - iEval (rewrite -bc_none) in "Hp".
      iApply (wp_bc_null_left with "Hfn Hp"). iIntros "Hp". iExists w. rewrite -bc_none. by iFrame.
  Qed.
End Missing.
