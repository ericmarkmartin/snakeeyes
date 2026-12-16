From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CPython Require Import ListRows ListExtendView.

Local Open Scope Z_scope.

Section OpenSource.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Implicit Types (w : sequence_world Id) (x y : Id) (header : sequence_header Id)
    (xs ys : list Id) (roots : gmultiset Id).

  (* The source row is borrowed while the receiver's row is open.
     Resources held outside list_rows, e.g. an immutable tuple, are
     returned to the caller after both success and failure. *)
  Definition extension_loan is_list q t w x ys (P : iProp Σ) :=
    (∀ roots, sequence_store γ η w roots -∗ other_lists token γ η ptr w x -∗
      ∃ flags src frac, ⌜items_live w ys⌝ ∗ sequence_store γ η w roots ∗
        extension_view is_list q t flags src frac (ptr <$> ys) ∗
        (extension_view is_list q t flags src frac (ptr <$> ys) -∗
          other_lists token γ η ptr w x ∗ P))%I.

  Lemma extension_from_list w x y header ys :
    x ≠ y -> payloads w !! y = Some (header, Published ListPayload ys) ->
    ⊢ extension_loan true (ptr y) (ptr (sequence_class header)) w x ys emp.
  Proof.
    intros Hxy Hy.
    have Hrow : delete x (payloads w) !! y = Some (header, Published ListPayload ys)
      by rewrite lookup_delete_ne.
    iIntros (roots) "Hseq Hrows".
    iEval (rewrite /other_lists (big_sepM_delete _ _ _ _ Hrow)) in "Hrows".
    iDestruct "Hrows" as "[[Hpub Hentry] Hrest]".
    iDestruct (published_live with "Hseq Hpub") as %Hlive.
    iDestruct (list_extension_view with "Hentry") as (src flags) "[Hview Hrestore]".
    iExists flags, src, 1%Qp. iFrame "Hseq Hview". iSplit; first done.
    iIntros "Hview". iPoseProof ("Hrestore" with "Hview") as "Hentry".
    rewrite /other_lists (big_sepM_delete _ _ _ _ Hrow). by iFrame.
  Qed.

  Lemma extension_from_tuple w x y header ys flags src frac :
    payloads w !! y = Some (header, Published TuplePayload ys) ->
    let view := extension_view false (ptr y) (ptr (sequence_class header))
      flags src frac (ptr <$> ys) in
    view -∗ extension_loan false (ptr y) (ptr (sequence_class header)) w x ys view.
  Proof.
    iIntros (Hy view) "Hview". iIntros (roots) "Hseq Hrest".
    iAssert (⌜items_live w ys⌝)%I as %Hlive.
    { iDestruct "Hseq" as "(%Hconsistent & Hobj & _)".
      iDestruct (store_closed with "Hobj") as %Hclosed.
      iPureIntro. by eapply published_items_live; [done|apply Hconsistent; eassumption]. }
    iExists flags, src, frac. iFrame "Hseq Hview". iSplit; first done. by iIntros "$".
  Qed.
End OpenSource.
