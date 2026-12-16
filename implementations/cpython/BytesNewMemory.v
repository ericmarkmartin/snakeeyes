From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC BytesNewRow.

Local Open Scope Z_scope.

Section Memory.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* A 1..6 byte payload is allocated with a request shorter than
     sizeof(PyBytesObject). The allocator must then provide bounds
     for the full record. The owned payload still has exactly n bytes. *)
  Definition bytes_bounds n :=
    (if bool_decide (n < 7)%nat then
       □ ∀ p, token ObjectDomain p (bytes_extent n) -∗ loc_in_bounds p 40
     else emp)%I.

  Lemma bytes_bounds_large n : (7 ≤ n)%nat -> ⊢ bytes_bounds n.
  Proof. intros Hn. rewrite /bytes_bounds bool_decide_false; last lia. done. Qed.

  Lemma bytes_raw_bounds p n :
    bytes_bounds n -∗ bytes_raw token p n -∗ loc_in_bounds p 40.
  Proof.
    iIntros "Hbounds (%raw & %Hlen & [_ Htoken] & Hraw)".
    rewrite /bytes_bounds. case_bool_decide as Hshort.
    - rewrite Hlen. by iApply "Hbounds".
    - iDestruct (heap_mapsto_loc_in_bounds with "Hraw") as "#Hb".
      iApply (loc_in_bounds_shorten with "Hb"). unfold bytes_extent in Hlen. lia.
  Qed.

  Lemma open_bytes_new p n :
    bytes_bounds n -∗ bytes_raw token p n -∗ bytes_blank token p n.
  Proof.
    iIntros "Hbounds Hraw". iAssert (loc_in_bounds p 40) as "#Hb".
    { by iApply (bytes_raw_bounds with "Hbounds Hraw"). }
    rewrite -split_raw_bytes. by iFrame "∗ Hb".
  Qed.
End Memory.
