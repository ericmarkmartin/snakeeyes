From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Analysis Identity CellAliases CellFacts ListTransfer
  TransferCells PairFacts.

Section Summary.
  Context {Id : Type}.
  Variable op : transfer side.
  Implicit Types (rows : duo (list Id)) (info : duo facts) (mem : cell_memory) (xs : list Id).

  Lemma source_count_matches rows info :
    counts_match rows info ->
    predicts_count (source_items op rows) (source_count op info).
  Proof.
    intros Hcounts. rewrite /source_items /source_count.
    destruct (transfer_source op); [apply Hcounts|done].
  Qed.

  Lemma source_cells_valid xs rows mem :
    memory_valid xs rows mem ->
    cells_valid xs (source_items op rows) (source_items op mem).
  Proof.
    intros Hmem. rewrite /source_items.
    destruct (transfer_source op); [apply Hmem|apply no_cells].
  Qed.

  Lemma transfer_counts mode s rows info :
    counts_match rows info ->
    counts_match (transfer_rows op s rows) (transfer_effect op mode s info).
  Proof.
    intros Hcounts a. rewrite /transfer_rows /transfer_effect /change_one.
    destruct (decide (a = s)) as [->|Hdiff].
    - rewrite !pick_focus /=. destruct mode; last done.
      have Hlen := Hcounts s. have Hsrc := source_count_matches _ _ Hcounts.
      destruct (stored_count (pick info s)) as [n|], (source_count op info) as [m|];
        try done. simpl in Hlen, Hsrc. subst n m. by apply transfer_length.
    - have -> : a = other s by destruct a, s; done.
      rewrite !pick_other. by apply Hcounts.
  Qed.

  Lemma transfer_memory_valid mode s xs rows info mem :
    counts_match rows info -> memory_valid xs rows mem ->
    memory_valid xs (transfer_rows op s rows) (transfer_memory op mode s info mem).
  Proof.
    intros Hcounts Hmem a. rewrite /transfer_rows /transfer_memory /change_one.
    destruct (decide (a = s)) as [->|Hdiff].
    - rewrite !pick_focus. destruct mode; last apply no_cells.
      have Hlen := Hcounts s. have Hsrc := source_count_matches _ _ Hcounts.
      destruct (stored_count (pick info s)) as [n|], (source_count op info) as [m|];
        try apply no_cells. simpl in Hlen, Hsrc. subst n m.
      apply transfer_cells_valid; [apply Hmem|by apply source_cells_valid].
    - have -> : a = other s by destruct a, s; done.
      rewrite !pick_other. by apply Hmem.
  Qed.
End Summary.
