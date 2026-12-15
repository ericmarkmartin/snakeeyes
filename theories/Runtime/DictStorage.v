From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Indexed Collections DictWalk DictMerge SequenceStorage.

(* These cells expose the same insertion order and holes as DictWalk.
   They describe a stable lookup, separate from running a hash or equality
   callback that could change the dictionary. *)
Section Cells.
  Context {Id : Type}.
  Implicit Types (xs : cells Id) (key value resident old y : Id).

  Fixpoint cell_refs xs : list Id :=
    match xs with
    | [] => []
    | None :: rest => cell_refs rest
    | Some (key, value) :: rest => key :: value :: cell_refs rest
    end.

  Lemma pair_in_refs xs key value :
    (key, value) ∈ live_entries xs -> key ∈ cell_refs xs /\ value ∈ cell_refs xs.
  Proof.
    induction xs as [|[[k v]|] rest IH]; simpl; first by rewrite elem_of_nil.
    - rewrite !elem_of_cons. naive_solver.
    - exact IH.
  Qed.

  Lemma live_entries_app xs ys :
    live_entries (xs ++ ys) = live_entries xs ++ live_entries ys.
  Proof. induction xs as [|[p|] xs IH]; simpl; congruence. Qed.

  Lemma next_cell_member xs i j key value :
    dict_next xs i = Some (j, (key, value)) -> (key, value) ∈ live_entries xs.
  Proof.
    intros Hnext. have Hi : (0 <= i)%Z.
    { unfold dict_next in Hnext. destruct (i <? 0)%Z eqn:Hi; first discriminate. by apply Z.ltb_ge. }
    have Hprogress := next_progress xs i Hi. rewrite Hnext in Hprogress.
    destruct Hprogress as [_ Htail]. unfold remaining in Htail.
    rewrite -(firstn_skipn (Z.to_nat i) xs) live_entries_app Htail elem_of_app elem_of_cons. auto.
  Qed.

  Variable equal : Id -> Id -> bool.

  Fixpoint find_cell key xs : option (Id * Id) :=
    match xs with
    | [] => None
    | None :: rest => find_cell key rest
    | Some (resident, old) :: rest =>
        if equal resident key then Some (resident, old) else find_cell key rest
    end.

  Fixpoint put_cells (replace : bool) key value xs : cells Id :=
    match xs with
    | [] => [Some (key, value)]
    | None :: rest => None :: put_cells replace key value rest
    | Some (resident, old) :: rest =>
        if equal resident key then Some (resident, if replace then value else old) :: rest
        else Some (resident, old) :: put_cells replace key value rest
    end.

  Fixpoint remove_cell key xs : cells Id :=
    match xs with
    | [] => []
    | None :: rest => None :: remove_cell key rest
    | Some (resident, old) :: rest =>
        if equal resident key then None :: rest
        else Some (resident, old) :: remove_cell key rest
    end.

  Definition displaced (replace : bool) key xs :=
    if replace then snd <$> find_cell key xs else None.

  Lemma found_resident key xs resident old :
    find_cell key xs = Some (resident, old) ->
    equal resident key = true /\ (resident, old) ∈ live_entries xs.
  Proof.
    induction xs as [|[[k v]|] rest IH]; simpl; first discriminate.
    - rewrite elem_of_cons. destruct (equal k key) eqn:Hk; last naive_solver.
      intros [= <- <-]. auto.
    - exact IH.
  Qed.

  Lemma displaced_in_refs replace key xs old :
    displaced replace key xs = Some old -> old ∈ cell_refs xs.
  Proof.
    rewrite /displaced. destruct replace; last discriminate.
    destruct (find_cell key xs) as [[resident v]|] eqn:Hfind; last discriminate.
    intros [= <-]. exact (proj2 (pair_in_refs _ _ _ (proj2 (found_resident _ _ _ _ Hfind)))).
  Qed.

  Lemma put_refs replace key value xs y :
    y ∈ cell_refs (put_cells replace key value xs) ->
    y = key \/ y = value \/ y ∈ cell_refs xs.
  Proof.
    induction xs as [|[[k v]|] rest IH]; simpl.
    - by rewrite !elem_of_cons.
    - destruct (equal k key), replace; simpl; rewrite !elem_of_cons; tauto.
    - exact IH.
  Qed.

  Lemma remove_refs key xs y :
    y ∈ cell_refs (remove_cell key xs) -> y ∈ cell_refs xs.
  Proof.
    induction xs as [|[[k v]|] rest IH]; simpl; first done.
    - destruct (equal k key); simpl; rewrite !elem_of_cons; tauto.
    - exact IH.
  Qed.

  Lemma keep_cells key value xs resident old :
    find_cell key xs = Some (resident, old) -> put_cells false key value xs = xs.
  Proof.
    induction xs as [|[[k v]|] rest IH]; simpl; first discriminate.
    - destruct (equal k key); intros Hfound; first done. by rewrite (IH Hfound).
    - intros Hfound. by rewrite (IH Hfound).
  Qed.

  Lemma replace_resident key value xs resident old :
    find_cell key xs = Some (resident, old) ->
    find_cell key (put_cells true key value xs) = Some (resident, value).
  Proof.
    induction xs as [|[[k v]|] rest IH]; simpl; first discriminate.
    - destruct (equal k key) eqn:Hmatch; simpl; rewrite Hmatch.
      + by intros [= <- <-].
      + exact IH.
    - exact IH.
  Qed.

  Lemma remove_length key xs : length (remove_cell key xs) = length xs.
  Proof.
    induction xs as [|[[k v]|] rest IH]; simpl; first done.
    - destruct (equal k key); simpl; congruence.
    - by rewrite IH.
  Qed.

  Lemma put_projection replace key value xs :
    live_entries (put_cells replace key value xs) =
      put equal replace key value (live_entries xs).
  Proof.
    induction xs as [|[[k v]|] rest IH]; simpl; first done.
    - destruct (equal k key); simpl; congruence.
    - exact IH.
  Qed.

  Definition replay_cell (replace : bool) xs (event : option (Id * Id)) :=
    match event with None => xs | Some (k,v) => put_cells replace k v xs end.

  (* Stable merge replay agrees with the public entry projection even
     if the target has holes and a search key differs from its resident. *)
  Lemma replay_projection replace xs events :
    live_entries (fold_left (replay_cell replace) events xs) =
    fold_left (replay_one equal replace) events (live_entries xs).
  Proof.
    revert xs. induction events as [|[[k v]|] tail IH]; simpl; intros xs; try done.
    by rewrite IH put_projection.
  Qed.
End Cells.

Definition dictionary_entry Id := (sequence_header Id * cells Id)%type.

(* Dictionary and sequence payloads share one object graph. Their table
   domains are disjoint. Ordinary objects need belong to neither table. *)
Record dictionary_world (Id : Type) `{Countable Id} := DictionaryWorld {
  sequence_part : sequence_world Id;
  dictionaries : gmap Id (dictionary_entry Id)
}.
Arguments dictionary_world _ {_ _}.
Arguments DictionaryWorld {Id _ _} _ _.
Arguments sequence_part {Id _ _} _.
Arguments dictionaries {Id _ _} _.

Section Storage.
  Context `{Countable Id}.
  Implicit Types (w : dictionary_world Id) (x : Id) (header : sequence_header Id) (xs : cells Id).

  Definition dict_record header xs :=
    ObjectRecord (sequence_class header) Ordinary (sequence_attributes header)
      (cell_refs xs ++ sequence_extras header).

  (* The graph update proof only depends on an ordinary object's strong
     edges. Reuse it without adding a list tag to the sequence table. *)
  Lemma dict_record_edges header xs :
    dict_record header xs = sequence_record header (Published ListPayload (cell_refs xs)).
  Proof. by rewrite /sequence_record /= occupied_full. Qed.

  Definition dict_consistent w :=
    forall x header xs, dictionaries w !! x = Some (header, xs) ->
      payloads (sequence_part w) !! x = None /\
      object_at (sequence_heap (sequence_part w)) x (dict_record header xs).

  Definition stored_cells w x := snd <$> (dictionaries w !! x).
  Definition stored_entries w x := live_entries <$> stored_cells w x.

  Lemma stored_positions_agree w x xs :
    stored_cells w x = Some xs -> stored_entries w x = Some (live_entries xs).
  Proof. by rewrite /stored_entries; intros ->. Qed.

  Definition put_dictionary w x header xs :=
    DictionaryWorld
      (SequenceWorld (<[x := Some (dict_record header xs)]> (sequence_heap (sequence_part w)))
                     (payloads (sequence_part w)))
      (<[x := (header, xs)]> (dictionaries w)).

  Lemma updated_cells w x header xs :
    stored_cells (put_dictionary w x header xs) x = Some xs.
  Proof. by rewrite /stored_cells /= lookup_insert_eq. Qed.

  Lemma updated_entries w x header xs :
    stored_entries (put_dictionary w x header xs) x = Some (live_entries xs).
  Proof. by apply stored_positions_agree, updated_cells. Qed.

  Lemma update_dict_consistent w x header xs :
    dict_consistent w -> payloads (sequence_part w) !! x = None ->
    dict_consistent (put_dictionary w x header xs).
  Proof.
    intros Hdict Hfree y hdr ys. simpl. destruct (decide (x = y)) as [->|Hne].
    - rewrite lookup_insert_eq. intros [= <- <-]. split; first done.
      by rewrite /object_at lookup_insert_eq.
    - rewrite lookup_insert_ne //. intros Hy. rewrite /object_at lookup_insert_ne //.
      exact (Hdict _ _ _ Hy).
  Qed.

  Lemma update_preserves_sequences w x header xs :
    consistent (sequence_part w) -> payloads (sequence_part w) !! x = None ->
    consistent (sequence_part (put_dictionary w x header xs)).
  Proof.
    intros Hseq Hfree y hdr phase. simpl. intros Hy.
    have Hne : x <> y by intros ->; rewrite Hfree in Hy; discriminate.
    rewrite /object_at lookup_insert_ne //. exact (Hseq _ _ _ Hy).
  Qed.

  Lemma sequence_preserves_dictionaries w x header phase :
    dict_consistent w -> dictionaries w !! x = None ->
    dict_consistent (DictionaryWorld (put_payload (sequence_part w) x header phase) (dictionaries w)).
  Proof.
    intros Hdict Hfree y hdr ys Hy. simpl in Hy.
    have Hne : x <> y by intros ->; rewrite Hfree in Hy; discriminate.
    rewrite /object_at /= !lookup_insert_ne //. exact (Hdict _ _ _ Hy).
  Qed.

  Lemma dictionary_refs_live w x header xs :
    heap_closed (sequence_heap (sequence_part w)) ->
    object_at (sequence_heap (sequence_part w)) x (dict_record header xs) ->
    items_live (sequence_part w) (cell_refs xs).
  Proof.
    rewrite dict_record_edges. intros Hheap Hx. eapply published_items_live; eassumption.
  Qed.

  Lemma update_dictionary_closed w x header before xs :
    heap_closed (sequence_heap (sequence_part w)) ->
    object_at (sequence_heap (sequence_part w)) x (dict_record header before) ->
    items_live (sequence_part w) (cell_refs xs) ->
    heap_closed (sequence_heap (sequence_part (put_dictionary w x header xs))).
  Proof.
    intros Hheap Hx Hlive. rewrite dict_record_edges in Hx.
    rewrite /put_dictionary /= dict_record_edges.
    exact (change_payload_closed _ _ _ _ (Published ListPayload (cell_refs xs))
      Hheap Hx (proj2 (full_slots_live _ _) Hlive)).
  Qed.

  (* A binding can expose these cells directly, or prove that its own
     cursor representation has the same projection. *)
  Lemma walk_entries {W E} (model : walk_model W Id E) (view : W -> dictionary_world Id)
      other x xs :
    (forall u y, positions model u y = stored_cells (view u) y) ->
    stored_cells (view other) x = Some xs ->
    entries (collections model) other x = Some (live_entries xs).
  Proof.
    intros Hpositions Hx. apply positions_agree. by rewrite Hpositions.
  Qed.
End Storage.
