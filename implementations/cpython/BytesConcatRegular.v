From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import Increment BytesNewFrame BytesNewAllocate
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatRelease ByteArrayConcatViews
  BytesConcatFrame BytesConcatEmpty BytesConcatAlias BytesConcatNew
  BytesConcatBoth BytesConcatViews.

Local Open Scope Z_scope.

Section Regular.
  Context `{!refinedcG Σ}.
  Implicit Types (xs ys : list byte) (C Err R yes no : iProp Σ) (Φ : val -> iProp Σ).

  Lemma bc_nonempty e p x n yes no :
    (0 < n)%nat -> ac_length p (Z.of_nat n) -∗
    (ac_length p (Z.of_nat n) -∗ no) -∗ bc_empty_test e p x yes no.
  Proof.
    iIntros (Hn) "Hlen Hskip". iExists n, emp%I, false. iFrame "Hlen". iSplitR; first done. iSplit.
    - iIntros "!>" (H). lia.
    - iIntros "Hlen _". rewrite bool_decide_false; last lia. by iApply "Hskip".
  Qed.

  Lemma bc_nonempty_views e s p q xs ys C Φ :
    (0 < length xs)%nat -> (0 < length ys)%nat ->
    ac_views (bc_buffers e) s xs ys C -∗
    (bc_lengths s (length xs) (length ys) (ac_views (bc_buffers e) s xs ys C) -∗
      ac_length (ac_va s) (Z.of_nat (length xs)) -∗
      ac_length (ac_vb s) (Z.of_nat (length ys)) -∗ bc_combined e s Φ) -∗
    bc_choose e s p q Φ (bc_combined e s Φ).
  Proof.
    iIntros (Hx Hy) "Hviews Hnext".
    iDestruct (ac_measure_views with "Hviews") as "(Hleft & Hright & Hrestore)".
    iApply (bc_nonempty with "Hleft"); first done. iIntros "Hleft".
    iApply (bc_nonempty with "Hright"); first done. iIntros "Hright".
    by iApply ("Hnext" with "Hrestore Hleft Hright").
  Qed.

  Lemma bc_oversized_views e s p q xs ys C Φ :
    (0 < length xs)%nat -> (0 < length ys)%nat ->
    Z.of_nat (length xs + length ys) > max_int i64 ->
    ac_views (bc_buffers e) s xs ys C -∗
    WP Call (Val (ac_oom (bc_buffers e))) [] {{ _, C -∗ Φ (val_of_loc NULL_loc) }} -∗
    bc_choose e s p q Φ (bc_combined e s Φ).
  Proof.
    iIntros (Hx Hy Hbound) "Hviews Herror".
    iApply (bc_nonempty_views with "Hviews"); [done|done|].
    iIntros "Hrestore Hleft Hright". iExists (length xs),(length ys). iFrame "Hleft Hright".
    rewrite bool_decide_true; last done. iIntros "Hleft Hright".
    iApply (wp_wand with "Herror"). iIntros (v) "Hpost".
    by iApply (ac_finish_views with "(Hrestore Hleft Hright) Hpost").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma bc_regular_views e d s p q xs ys refs C Err R Φ :
    (0 < length xs)%nat -> (0 < length ys)%nat ->
    Z.of_nat (length xs + length ys) ≤ max_int i64 ->
    bc_copy_entries token e d (length xs + length ys) -∗ low_count (bn_type d) refs -∗
    bytes_paths d (length xs + length ys) Err R -∗ ac_views (bc_buffers e) s xs ys C -∗
    bc_publish token d refs (xs ++ ys) C Err R Φ -∗
    bc_choose e s p q Φ (bc_combined e s Φ).
  Proof.
    iIntros (Hx Hy Hbound) "Hentries Htype Hpaths Hviews Hpost".
    iApply (bc_nonempty_views with "Hviews"); [done|done|].
    iIntros "Hrestore Hleft Hright". iExists (length xs),(length ys). iFrame "Hleft Hright".
    rewrite bool_decide_false; last lia.
    iApply (bc_views_request with "Hentries Htype Hpaths Hrestore Hpost"). lia.
  Qed.
End Regular.
