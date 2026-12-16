From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.CAPI Require Import Reference StringMutation.
From SnakeEyes.CPython Require Import ReserveCells Release ReleaseCode ClearSlot BytesConcatMissing
  UnicodeJoinFrame UnicodeAppendClear UnicodeAppendArguments.

Section Release.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : mutation_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owned : loc -> O -> iProp Σ.

  Definition ua_release e :=
    (∃ dealloc check, fntbl_entry (ua_dec e) (impl_Py_DECREF dealloc check) ∗
       fntbl_entry check impl_snakeeyes_immortal_bit ∗
       release_counts runtime owned (release model) dealloc)%I.

  Lemma ua_drop_slot e pv left w err (R : iProp Σ) :
    ua_release e -∗ strong_slot owned pv left -∗ runtime w err -∗
    (∀ after, ⌜Runtime.StringMutation.drop model left err w after⌝ -∗
       strong_slot owned pv None -∗ runtime after err -∗ R) -∗
    ua_cleanup e pv (λ _, R).
  Proof.
    iIntros "Hrelease Hp Hw Hnext". destruct left as [x|].
    - iDestruct "Hp" as (r Hr) "[Hr Howned]".
      iDestruct "Howned" as (p [Hv Hnz]) "Howned".
      rewrite val_to_of_loc in Hv. injection Hv as <-.
      iDestruct "Hrelease" as (dealloc check) "(Hdec & Htest & #Hcounts)".
      iPoseProof ("Hcounts" $! r x w err with "[] Howned Hw") as "Hrel"; first done.
      iExists r. iSplitL "Hr"; first by iFrame.
      rewrite /ua_error /clear_slot bool_decide_false; last by intros ->.
      iSplit.
      { iDestruct "Hrel" as (n k _) "[[#Hb _] _]".
        iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iIntros "Hslot". iPoseProof (release_nonnull with "Hdec Htest Hrel") as "Hdo".
      iApply (wp_wand with "Hdo"). iIntros (v) "(%after & %Hdrop & Hw)".
      iApply ("Hnext" $! after with "[] [Hslot] Hw"); first done. by rewrite -bc_none.
    - iExists NULL_loc. iSplitL "Hp"; first by rewrite bc_none.
      rewrite /ua_error /clear_slot bool_decide_true; last done.
      iIntros "Hslot". iApply ("Hnext" $! w with "[] [Hslot] Hw"); first done.
      by rewrite -bc_none.
  Qed.
End Release.
