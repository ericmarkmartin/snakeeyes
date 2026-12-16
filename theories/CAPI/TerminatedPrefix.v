From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import FormatStream.
From SnakeEyes.CAPI Require Import CString StringBuffers.

Lemma byte_list_eq (bs cs : list byte) :
  byte_val <$> bs = byte_val <$> cs -> bs = cs.
Proof.
  revert cs. induction bs as [|b bs IH]; intros [|c cs] H; try done.
  rewrite !fmap_cons in H. injection H as He Hrest.
  f_equal; [by apply byte_eq|by apply IH].
Qed.

(* A sized loan can have any number of embedded NULs. Preserve every
   byte beyond the first terminator when lending its C-string prefix. *)
Lemma split_terminated (bytes : list byte) :
  ∃ pre tail, byte0 ∉ pre ∧ byte_val <$> pre = c_prefix (byte_val <$> bytes) ∧
    terminated bytes = terminated pre ++ tail.
Proof.
  induction bytes as [|b bs (pre & tail & Hnul & Hval & He)].
  - exists [], []. split; [set_solver|done].
  - destruct (decide (b = byte0)) as [->|Hnz].
    + exists [], (terminated bs). split; [set_solver|done].
    + have Hne : byte_val b ≠ 0 by intros H; apply Hnz; apply byte_eq.
      exists (b :: pre),tail. split; first by rewrite elem_of_cons; intuition.
      split.
      * rewrite !fmap_cons /= Hval. by rewrite (proj2 (Z.eqb_neq _ _) Hne).
      * change (MByte b None :: terminated bs = MByte b None :: (terminated pre ++ tail)).
        by rewrite He.
Qed.

Section CString.
  Context `{!refinedcG Σ}.

  Lemma lend_prefix k data v restore :
    read_loan k data v restore -∗
    ⌜val_to_loc v = Some k ∧ k.2 ≠ 0⌝ ∗ wp_if_precond k ∗
    ∃ q, ⌜(q < 1)%Qp⌝ ∗ cstring_fraction k q (c_prefix data) ∗
      (cstring_fraction k q (c_prefix data) -∗ restore).
  Proof.
    iIntros "[%Hk H]".
    iDestruct "H" as (p bs q (Hv & Hnz & Hq & Hbs & _)) "[Hbytes Hclose]".
    have Heq : p = k by congruence. subst p.
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hbounds".
    iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
    destruct (split_terminated bs) as (pre & tail & Hnul & Hval & He).
    rewrite Hbs in Hval. rewrite /terminated in He. rewrite He heap_mapsto_app.
    iDestruct "Hbytes" as "[Hpre Htail]". iExists q. iSplit; first done.
    iSplitL "Hpre"; first by iExists pre; iFrame.
    iIntros "Hpre". iDestruct "Hpre" as (cs (_ & Hcs & _)) "Hpre".
    have -> : cs = pre by apply byte_list_eq; congruence.
    iApply "Hclose". by iFrame.
  Qed.
End CString.
