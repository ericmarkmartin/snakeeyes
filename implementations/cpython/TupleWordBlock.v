From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import GCLinks GCNew GCAllocRaw MemoryGC InitVar
  TupleCollectCode TupleArrayFrame TupleSlots TupleLimit TupleRaw.

Local Open Scope Z_scope.

Definition tuple_words n := (5 + Z.to_nat n)%nat.

Lemma tuple_word_extent n :
  0 ≤ n -> Z.of_nat (word_extent (tuple_words n)) = 16 + tuple_bytes n.
Proof.
  change (0 ≤ n -> Z.of_nat (8 * (5 + Z.to_nat n)) = 16 + (24 + 8 * n)).
  lia.
Qed.

Section Block.
  Context `{!refinedcG Σ}.

  Lemma words_to_inline p n :
    word_array p n -∗ inline_space p n.
  Proof.
    revert p. induction n as [|n IH]; iIntros (p) "H"; first done.
    iDestruct (word_array_cons with "H") as "[Hfirst Hrest]".
    simpl. iFrame "Hfirst". by iApply IH.
  Qed.

  Definition tuple_payload_space n p :=
    (loc_in_bounds p (ly_size struct_tupleobject) ∗ inline_space (tuple_start p) (Z.to_nat n))%I.

  (* Two links, three header words, then one word per slot. The last
     word of sizeof(PyTupleObject) is already the first slot. *)
  Lemma tuple_word_memory n m :
    0 < n -> word_array m (tuple_words n) -∗
    prefix_space (gc_object m) ∗
    raw_block (λ p, size_space p ∗ tuple_payload_space n p)%I (gc_object m).
  Proof.
    iIntros (Hn) "H".
    iDestruct (gc_word_memory m (S (Z.to_nat n)) with "H") as "[$ ($ & $ & $ & #Hb & Hwords)]".
    iDestruct (word_array_cons_at with "Hwords") as "[Hsize Hslots]".
    iSplitL "Hsize".
    { iFrame "Hsize". iApply (loc_in_bounds_shorten with "Hb").
      change (24 ≤ 16 + 8 * S (Z.to_nat n))%nat. lia. }
    iSplit.
    - iApply (loc_in_bounds_shorten with "Hb").
      change (32 ≤ 16 + 8 * S (Z.to_nat n))%nat. lia.
    - rewrite tuple_start_offset. by iApply words_to_inline.
  Qed.
End Block.
