From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Palladium Require Import Analysis Identity CellAliases CellFacts ListTransfer.

Definition take_cells n (cells : cell_map) := filter (λ p, p.1 < n) cells.
Definition drop_cells n (cells : cell_map) :=
  (λ p, (p.1 - n,p.2)) <$> filter (λ p, n ≤ p.1) cells.
Definition append_cells n (xs ys : cell_map) :=
  xs ++ ((λ p, (n + p.1,p.2)) <$> ys).

Section Structure.
  Context {Id : Type}.
  Implicit Types (xs items values : list Id) (cells extra : cell_map).

  Lemma take_cells_valid xs items cells i :
    cells_valid xs items cells -> cells_valid xs (take i items) (take_cells i cells).
  Proof.
    intros H j k Hin. apply list_elem_of_filter in Hin as [Hlt Hin]. simpl in Hlt.
    rewrite lookup_take_lt; last done. by apply H.
  Qed.

  Lemma drop_cells_valid xs items cells i :
    cells_valid xs items cells -> cells_valid xs (drop i items) (drop_cells i cells).
  Proof.
    intros H j k Hin. apply list_elem_of_fmap in Hin as ([p q] & [= -> ->] & Hin).
    apply list_elem_of_filter in Hin as [Hle Hin]. simpl in Hle.
    rewrite lookup_drop. replace (i + (p - i)) with p by lia. by apply H.
  Qed.

  Lemma append_cells_valid xs items values cells extra :
    cells_valid xs items cells -> cells_valid xs values extra ->
    cells_valid xs (items ++ values) (append_cells (length items) cells extra).
  Proof.
    intros Hl Hr j k Hin. apply elem_of_app in Hin as [Hin|Hin].
    - destruct (Hl _ _ Hin) as (y & Hi & Hy).
      exists y. split; [by apply lookup_app_l_Some|done].
    - apply list_elem_of_fmap in Hin as ([p q] & [= -> ->] & Hin).
      rewrite lookup_app_r; last lia. replace (length items + p - length items) with p by lia.
      by apply Hr.
  Qed.
End Structure.

Definition transfer_cells op n m target replacement :=
  let lo := transfer_start (A := side) op n in
  let hi := transfer_stop op n in
  append_cells lo (take_cells lo target)
    (append_cells m replacement (drop_cells hi target)).

Lemma transfer_cells_valid {Id} (xs items values : list Id) cells extra op :
  cells_valid xs items cells -> cells_valid xs values extra ->
  cells_valid xs (transfer_items op items values)
    (transfer_cells op (length items) (length values) cells extra).
Proof.
  intros Hl Hr. rewrite /transfer_cells transfer_parts.
  have Hbounds := transfer_bounds op (length items).
  have Hlen : length (take (transfer_start op (length items)) items) =
      transfer_start op (length items) by rewrite length_take Nat.min_l; lia.
  rewrite -{2}Hlen. apply append_cells_valid; first by apply take_cells_valid.
  apply append_cells_valid; [done|by apply drop_cells_valid].
Qed.

Section Summary.
  Variable op : transfer side.
  Implicit Types (info : duo facts) (mem : cell_memory).

  Definition source_items {A} (rows : duo (list A)) :=
    match transfer_source op with None => [] | Some a => pick rows a end.
  Definition source_count info :=
    match transfer_source op with None => Some 0 | Some a => stored_count (pick info a) end.

  Definition transfer_rows {Id} s (rows : duo (list Id)) :=
    change_one s (transfer_items op (pick rows s) (source_items rows)) rows.

  Definition transfer_effect mode s info :=
    let count := match mode, stored_count (pick info s), source_count info with
                 | TrackUpdates, Some n, Some m => Some (transfer_count op n m)
                 | _, _, _ => None
                 end in
    change_one s (Facts count (known_slot (pick info s))) info.

  Definition transfer_memory mode s info mem :=
    let cells := match mode, stored_count (pick info s), source_count info with
                 | TrackUpdates, Some n, Some m =>
                     transfer_cells op n m (pick mem s) (source_items mem)
                 | _, _, _ => []
                 end in
    change_one s cells mem.
End Summary.
