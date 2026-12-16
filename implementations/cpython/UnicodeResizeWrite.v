From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeExtent UnicodeNewFrame
  UnicodeAllocator UnicodeJoinFrame UnicodeJoinSource UnicodeJoinText UnicodeJoinCopy
  UnicodeCopyViews UnicodeCopyAt UnicodeCopyWriter UnicodeResizePrefix.

Local Open Scope Z_scope.

Section Writer.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The destination keeps the source storage class, including an
     over-wide class whose discarded suffix held a larger code point. *)
  Lemma wp_ur_write u e links new p x s n r (R : iProp Σ) :
    uj_text x s -> Z.of_nat n ≤ allocation_limit (ui_class x) ->
    cc_entries (uj_copy u) e links x (ui_class x) -∗ uj_source p x -∗
    new_owner token new r (ui_class x) (Z.of_nat n) -∗
    (uj_source p x -∗ ur_prefix token new r (ui_class x) n (take n s) -∗ R) -∗
    uj_copy_at u r 0 p (Nat.min n (ui_count x)) R.
  Proof.
    iIntros (Htext Hfit) "Hcopy Hsource Howner Hnext".
    have Hlen : length (take n s) = Nat.min n (ui_count x) by rewrite length_take (proj1 Htext).
    have Hchars : uj_fits (ui_class x) (take n s).
    { apply Forall_take. exact (proj1 (proj2 Htext)). }
    iDestruct (ur_source_prefix p x s n Htext with "Hsource") as
      "(%Hshape & Hheader & Hinput & Hclose)".
    iDestruct (ur_prefix_space token new r _ n (take n s) ltac:(lia) Hchars with "Howner") as
      (old Hold) "(Hrecord & Hdest & Hfinish)".
    rewrite -Hlen.
    iApply (wp_uj_copy_span u e links r 0 p x (ui_class x) (Z.of_nat n)
      (length (take n s)) (uj_units (ui_class x) (take n s)) old _ Hshape eq_refl Hfit ltac:(lia) (uj_units_size _ _) Hold
      with "Hcopy Hheader Hinput Hrecord Hdest").
    iIntros "Hheader Hinput Hrecord Hdest".
    by iApply ("Hnext" with "(Hclose Hheader Hinput) (Hfinish Hrecord Hdest)").
  Qed.
End Writer.
