From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import SizeDispatch.

Section Share.
  Context `{!refinedcG Σ}.

  (* Each reader needs only a positive fraction of ob_type. The
     enclosing allocation bounds can be used by both projections. *)
  Lemma share_object_type p t :
    object_type p t -∗ object_type p t ∗ object_type p t.
  Proof.
    iIntros "(#Hp & %Hl & Ht)". iDestruct "Ht" as (q) "[H1 H2]".
    iSplitL "H1"; iFrame "Hp"; iSplit; try done; iExists (q / 2)%Qp; done.
  Qed.
End Share.
