From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeNewFrame UnicodeAllocator
  UnicodeJoinFrame UnicodeJoinText UnicodeJoinCopy UnicodeCopyViews UnicodeCopyAt
  UnicodeCopyWriter UnicodeResizePrefix UnicodeSubtypeSource UnicodeSubtypeRead.

Local Open Scope Z_scope.

Section Writer.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma wp_us_write u e links new p c s d n r (R : iProp Σ) :
    Z.of_nat n ≤ allocation_limit c ->
    cc_entries (uj_copy u) e links (us_input c s d) c -∗ us_text p c s d -∗
    new_owner token new r c (Z.of_nat n) -∗
    (us_text p c s d -∗ ur_prefix token new r c n (take n s) -∗ R) -∗
    uj_copy_at u r 0 p (Nat.min n (length s)) R.
  Proof.
    iIntros (Hfit) "#Hentries (%Hchars & Hview & Hlen & Hbytes) Howner Hnext".
    have Hsplit : uj_units c s = uj_units c (take n s) ++ uj_units c (drop n s)
      by rewrite -uj_units_app take_drop.
    iEval (rewrite Hsplit heap_mapsto_app) in "Hbytes".
    iDestruct "Hbytes" as "[Hinput Hrest]".
    have Hpre : uj_fits c (take n s) by apply Forall_take.
    have Hpart : (length (take n s) ≤ n)%nat by rewrite length_take; lia.
    iDestruct (ur_prefix_space token new r _ n (take n s) Hpart Hpre with "Howner") as
      (old Hold) "(Hrecord & Hdest & Hfinish)".
    iPoseProof "Hentries" as "(_ & _ & #Hkind & #Hfrom & _)".
    iPoseProof (us_copy_view e links p c d with "Hkind Hfrom") as "#Hread".
    rewrite -(length_take s n).
    iApply (wp_uj_copy_span_from u e links r 0 p (us_input c s d) c (Z.of_nat n)
      (length (take n s)) (uj_units c (take n s)) old (us_view p c d) _
      Hfit ltac:(lia) (uj_units_size _ _) Hold with
      "Hentries Hread Hview Hinput Hrecord Hdest").
    iIntros "Hview Hinput Hrecord Hdest".
    iApply ("Hnext" with "[-Hrecord Hdest Hfinish] (Hfinish Hrecord Hdest)").
    rewrite /us_text Hsplit heap_mapsto_app. by iFrame.
  Qed.
End Writer.
