From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.Palladium Require Import Sequences Analysis ListEdits Identity CellAliases CellFacts.

Section Cells.
  Context {Id : Type}.
  Implicit Types (items xs : list Id) (rows : duo (list Id))
    (cells : cell_map) (mem : cell_memory) (x y : Id).

  Lemma append_valid xs items cells count x k :
    cells_valid xs items cells -> predicts_count items count -> reverse xs !! k = Some x ->
    cells_valid xs (items ++ [x]) (append_mark count cells k).
  Proof.
    intros Hcells Hlen Hx i j Hin.
    destruct count as [n|]; simpl in *.
    - subst n. apply elem_of_cons in Hin as [[= -> ->]|Hin].
      + exists x. by rewrite lookup_app_r // Nat.sub_diag.
      + destruct (Hcells _ _ Hin) as (y & Hi & Hj).
        exists y. split; [by apply lookup_app_l_Some|done].
    - destruct (Hcells _ _ Hin) as (y & Hi & Hj).
      exists y. split; [by apply lookup_app_l_Some|done].
  Qed.

  Lemma replace_valid xs items cells n old x k :
    cells_valid xs items cells -> at_index items n = Some old ->
    reverse xs !! k = Some x ->
    cells_valid xs (replace_at items n x) (set_cell cells (Z.to_nat n) k).
  Proof.
    intros Hcells Hhit Hx i j Hin.
    have Hlt := lookup_lt_Some _ _ _ (index_lookup _ _ _ Hhit).
    rewrite /replace_at -insert_take_drop; last done.
    apply elem_of_cons in Hin as [[= -> ->]|Hin].
    - exists x. by rewrite list_lookup_insert_eq.
    - apply list_elem_of_filter in Hin as [Hne Hin]. simpl in Hne.
      rewrite list_lookup_insert_ne; last done. by apply Hcells.
  Qed.

  Lemma insert_valid xs items cells i x k :
    cells_valid xs items cells -> i ≤ length items -> reverse xs !! k = Some x ->
    cells_valid xs (take i items ++ x :: drop i items) (insert_mark i cells k).
  Proof.
    intros Hcells Hle Hx j r Hin.
    have Hlen : length (take i items) = i by rewrite length_take Nat.min_l.
    apply elem_of_cons in Hin as [[= -> ->]|Hin].
    - exists x. rewrite lookup_app_r; last lia. by rewrite Hlen Nat.sub_diag.
    - apply list_elem_of_fmap in Hin as ([t l] & Heq & Hin).
      destruct (Hcells _ _ Hin) as (y & Ht & Hl). exists y.
      rewrite /shift /= in Heq. destruct (Nat.ltb t i) eqn:Hcmp.
      + apply Nat.ltb_lt in Hcmp. injection Heq as -> ->.
        split; last done. apply lookup_app_l_Some. by rewrite lookup_take_lt.
      + apply Nat.ltb_ge in Hcmp. injection Heq as -> ->.
        split; last done. rewrite lookup_app_r; last lia. rewrite Hlen.
        replace (S t - i) with (S (t - i)) by lia. simpl. rewrite lookup_drop.
        by replace (i + (t - i)) with t by lia.
  Qed.

  Lemma reverse_valid xs items cells :
    cells_valid xs items cells ->
    cells_valid xs (rev items) (reverse_mark (length items) <$> cells).
  Proof.
    intros Hcells i k Hin. apply list_elem_of_fmap in Hin as ([t l] & Heq & Hin).
    destruct (Hcells _ _ Hin) as (y & Ht & Hl). exists y.
    rewrite /reverse_mark /= in Heq. injection Heq as -> ->. split; last done.
    have Hlt := lookup_lt_Some _ _ _ Ht. rewrite rev_alt -/(reverse _) reverse_lookup; last lia.
    by replace (length items - S (length items - S t)) with t by lia.
  Qed.

  Local Lemma insert_position items n :
    insertion_offset items n ≤ length items.
  Proof.
    rewrite /insertion_offset. destruct (Z.ltb n 0) eqn:Hneg.
    - apply Z.ltb_lt in Hneg. lia.
    - lia.
  Qed.

  Variable receivers : duo Id.
  Local Notation ids ys := (ys ++ [receivers.1;receivers.2]).

  Lemma cells_after_edit ys items cells count op updated :
    cells_valid (ids ys) items cells -> predicts_count items count ->
    edit_items (pick receivers) op items = Some updated ->
    cells_valid (ids ys) updated (edited_cells count op cells).
  Proof.
    intros Hcells Hcount Hhit. destruct op as [a|n a|n a|]; simpl in Hhit |- *.
    - injection Hhit as <-. apply append_valid; [done|done|apply argument_index].
    - injection Hhit as <-. destruct count as [size|].
      + simpl in Hcount. subst size. rewrite /insert_at.
        apply insert_valid; [done|exact (insert_position items n)|apply argument_index].
      + destruct (Z.eqb n 0) eqn:Hz; last apply no_cells.
        apply Z.eqb_eq in Hz. subst n.
        have -> : insert_at items 0 (pick receivers a) = pick receivers a::items.
        { rewrite /insert_at /insertion_offset /=. by destruct (length items). }
        exact (insert_valid (ids ys) items cells 0 (pick receivers a) (receiver_offset a)
          Hcells (Nat.le_0_l _) (argument_index receivers ys a)).
    - destruct (at_index items n) as [old|] eqn:Hread; last discriminate.
      injection Hhit as <-. eapply replace_valid; [done|exact Hread|apply argument_index].
    - injection Hhit as <-. destruct count as [size|]; last apply no_cells.
      simpl in Hcount. subst size. by apply reverse_valid.
  Qed.

  Lemma memory_after_edit ys rows mem info mode op s updated :
    memory_valid (ids ys) rows mem ->
    predicts_count (pick rows s) (stored_count (pick info s)) ->
    edit_items (pick receivers) op (pick rows s) = Some updated ->
    memory_valid (ids ys) (change_one s updated rows) (edit_memory mode info op s mem).
  Proof.
    intros Hvalid Hcount Hedit a. rewrite /edit_memory /change_one.
    destruct (decide (a = s)) as [->|Hne].
    - rewrite !pick_focus. destruct mode; last apply no_cells.
      apply (cells_after_edit ys (pick rows s)); [apply Hvalid|done|done].
    - have -> : a = other s by destruct a, s; done.
      rewrite !pick_other. by apply Hvalid.
  Qed.

  Lemma memory_after_hook ys rows mem info mode f s :
    memory_valid (ids ys) rows mem ->
    predicts_count (pick rows s) (stored_count (pick info s)) ->
    memory_valid (ids ys) (change_one s (next_items f (pick receivers s) (pick rows s)) rows)
      (hook_memory mode info f s mem).
  Proof.
    intros Hvalid Hcount a. rewrite /hook_memory /change_one.
    destruct (decide (a = s)) as [->|Hne].
    - rewrite !pick_focus. destruct f; simpl; try apply Hvalid; try apply no_cells;
        destruct mode; try apply no_cells.
      all: apply append_valid; [apply Hvalid|done|apply argument_index].
    - have -> : a = other s by destruct a, s; done.
      rewrite !pick_other. by apply Hvalid.
  Qed.
End Cells.
