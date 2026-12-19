From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Evaluation VectorArguments ExtendedStages.
From SnakeEyes.Iris Require Import OperatorPhase LoanList ExtendedInputs.
From SnakeEyes.CAPI Require Import Reference PointerArray Evaluation HandleTable HandleDrop.

Section Layout.
  Context `{!refinedcG Σ} {O : Type}.
  Variable tab : table O.
  Variable hold : O -> iProp Σ.
  Local Notation ptr := (address tab).
  Local Notation receiver := (at_pointer tab hold).
  Local Notation live := (live_argument receiver).

  Lemma nullable_pointer p x :
    live p x ⊣⊢ ⌜p = location tab x⌝ ∗ accepted_ref hold x.
  Proof.
    destruct x as [x|]; last by rewrite right_id.
    iSplit.
    - by iIntros "[_ $]".
    - iIntros "[-> Hx]". iSplit; first by iPureIntro; apply nonnull. by iFrame.
  Qed.

  Lemma element_addresses ps xs :
    ([∗ list] p;x ∈ ps;xs,live p (Some x)) ⊣⊢
    ⌜ps = ptr <$> xs⌝ ∗ list_borrowed hold xs.
  Proof.
    revert ps. induction xs as [|x xs IH]; iIntros (ps).
    - rewrite /list_borrowed big_sepL_nil. iSplit.
      + iIntros "H". iDestruct (big_sepL2_nil_inv_r with "H") as %->. done.
      + iIntros "[-> _]". by rewrite fmap_nil big_sepL2_nil.
    - iSplit.
      + iIntros "H". iDestruct (big_sepL2_cons_inv_r with "H") as (p tail ->) "[Hp Htail]".
        iEval (rewrite IH) in "Htail". iDestruct "Htail" as "[-> Hxs]".
        iDestruct "Hp" as "[_ [-> Hx]]". rewrite /list_borrowed big_sepL_cons. by iFrame.
      + iIntros "[-> [Hx Hxs]]". rewrite fmap_cons big_sepL2_cons IH.
        iFrame. iSplit; [iSplit; first by iPureIntro; apply nonnull|]; done.
  Qed.

  Definition cells p xs := (∃ q,pointer_array p q (ptr <$> xs))%I.

  Lemma array_layout p xs :
    array receiver p xs ⊣⊢ cells p xs ∗ list_borrowed hold xs.
  Proof.
    iSplit.
    - iIntros "H". iDestruct "H" as (q ps) "[Hcells Hxs]".
      iEval (rewrite element_addresses) in "Hxs". iDestruct "Hxs" as "[-> $]".
      by iExists q.
    - iIntros "[Hcells Hxs]". iDestruct "Hcells" as (q) "H".
      iExists q,(ptr <$> xs). rewrite element_addresses. by iFrame.
  Qed.

  Definition positions a (x : request O) :=
    let e := x.1 in let p := x.2 in
      counts a p ∧ (basic a).1.1 = ptr (compiled e) ∧
      (basic a).1.2 = ptr (global_dict e) ∧ (basic a).2 = location tab (local_map e) ∧
      kwdefs a = location tab (keyword_defaults p) ∧ closed a = location tab (closure p).

  Definition words a (x : request O) : iProp Σ :=
    let p := x.2 in let v := arguments p in
    (⌜positions a x⌝ ∗ cells (args a) (vector_positional v) ∗
      cells (kws a) (interleave (vector_keywords v)) ∗ cells (defs a) (defaults p))%I.

  (* Borrowing handles and sharing the array storage are independent.
     This equivalence retains the public existential cell fractions. *)
  Theorem layout a x :
    extended_input receiver a x.1 x.2 ⊣⊢ words a x ∗ resources hold x.
  Proof.
    rewrite /extended_input /input !nullable_pointer !array_layout /words /positions /resources
      /EvalInputs.resources.
    iSplit.
    - iIntros "(%Hn & [[%Hco Hco] [[%Hg Hg] [%Hl Hl]]] &
        [Hpos Ha] & [Hkeys Hk] & [Hds Hd] & [%Hkd Hkd] & [%Hcl Hcl])".
      iFrame. by iPureIntro.
    - iIntros "([%Hc Hcells] & [Hco [Hg Hl]] & Ha & Hk & Hd & Hkd & Hcl)".
      destruct Hc as (Hn & Hco & Hg & Hl & Hkd & Hcl).
      iDestruct "Hcells" as "(Hpos & Hkeys & Hds)". by iFrame.
  Qed.
End Layout.
