From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Indexed.
From SnakeEyes.Palladium Require Import Sequences Analysis ListEdits Identity IdentityFacts CellAliases.

Section Cells.
  Context {Id : Type}.
  Implicit Types (items xs : list Id) (rows : duo (list Id))
    (cells : cell_map) (mem : cell_memory) (x y : Id) (hs : list hint).

  Definition cells_valid xs items cells :=
    ∀ i k, (i,k) ∈ cells -> ∃ y, items !! i = Some y ∧ reverse xs !! k = Some y.

  Definition memory_valid xs rows mem := ∀ s, cells_valid xs (pick rows s) (pick mem s).

  Lemma no_cells xs items : cells_valid xs items [].
  Proof. intros i k. by rewrite elem_of_nil. Qed.

  Lemma no_memory xs rows : memory_valid xs rows empty_memory.
  Proof. intros []; apply no_cells. Qed.

  Lemma argument_index (d : duo Id) xs s :
    reverse (xs ++ [d.1;d.2]) !! receiver_offset s = Some (pick d s).
  Proof. rewrite reverse_app. by destruct s. Qed.

  Lemma memory_push xs rows mem x :
    memory_valid xs rows mem -> memory_valid (x::xs) rows mem.
  Proof.
    intros H s i k Hin. destruct (H s i k Hin) as (y & Hi & Hk).
    exists y. split; first done. rewrite reverse_cons. by apply lookup_app_l_Some.
  Qed.

  Lemma cell_save xs items cells i k y :
    cells_valid xs items cells ->
    items !! i = Some y -> reverse xs !! k = Some y ->
    cells_valid xs items (set_cell cells i k).
  Proof.
    intros Hcells Hi Hk j t Hj. apply elem_of_cons in Hj as [[= -> ->]|Hj]; first by eexists.
    apply list_elem_of_filter in Hj as [_ Hin]. by apply Hcells.
  Qed.

  Lemma index_lookup items n y :
    at_index items n = Some y -> items !! Z.to_nat n = Some y.
  Proof.
    rewrite /at_index. destruct (Z.ltb n 0); first discriminate.
    generalize (Z.to_nat n). induction items; intros [|k]; simpl; try done. by apply IHitems.
  Qed.

  Lemma save_valid xs rows hs mem s n y :
    length xs = length hs -> memory_valid xs rows mem ->
    at_index (pick rows s) n = Some y ->
    memory_valid (y::xs) rows (save_read mem s n hs).
  Proof.
    intros Hlen H Hhit a. have Hpush := memory_push _ _ _ y H.
    destruct (decide (a = s)) as [->|Hne].
    - rewrite /save_read /change_one pick_focus. apply (cell_save _ _ _ _ _ y).
      + by apply Hpush.
      + by apply index_lookup.
      + rewrite reverse_cons lookup_app_r length_reverse Hlen; last lia.
        by rewrite Nat.sub_diag.
    - have -> : a = other s by destruct a, s; done.
      rewrite /save_read /change_one pick_other. by apply Hpush.
  Qed.

  Context `{!EqDecision Id}.
  Variable receivers : duo Id.

  Lemma reload_valid xs items hs cells n y :
    valid_hints receivers xs hs ->
    cells_valid xs items cells ->
    at_index items n = Some y ->
    valid_hints receivers (y::xs) (reload cells n hs::hs).
  Proof.
    intros Hvalid Hcells Hhit. rewrite /reload.
    destruct (list_find _ cells) as [[j [i k]]|] eqn:Hfind; last by apply fresh_origin.
    apply list_find_Some in Hfind as [Hj [Heq _]]. simpl in Heq. subst i.
    destruct (Hcells _ _ (list_elem_of_lookup_2 _ _ _ Hj)) as (z & Hi & Hk).
    rewrite (index_lookup _ _ _ Hhit) in Hi. injection Hi as <-.
    apply reverse_lookup_Some in Hk as [Hx _]. rewrite (hint_count _ _ _ Hvalid) in Hx.
    destruct (hs !! (length hs - S k)) as [h|] eqn:Hh; last by apply fresh_origin.
    destruct (copy_origin _ _ _ _ _ Hvalid Hh) as (u & Hu & Hcopy).
    rewrite Hx in Hu. by injection Hu as <-.
  Qed.
End Cells.
