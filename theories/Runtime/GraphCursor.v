From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Objects Protocol Indexed Collections
  SequenceStorage DictWalk DictStorage IdentityTable DictStorageUpdate.

(* Read physical cells in insertion order. The receiver can be a subclass.
   The table, not a method on the receiver, determines the next pair. *)
Section Cursor.
  Context `{Countable Id}.
  Local Notation state := (dictionary_world Id).
  Local Notation graph w := (sequence_heap (sequence_part w)).
  Implicit Types (w : state) (xs : cells Id) (x key v : Id) (i j : Z).

  Definition cursor w (a : Id * Z) :=
    match stored_cells w a.1 with
    | Some xs => dict_next xs a.2
    | None => None
    end.

  Lemma cursor_at w x xs i :
    stored_cells w x = Some xs -> cursor w (x,i) = dict_next xs i.
  Proof. intros Hx. by rewrite /cursor /= Hx. Qed.

  Lemma cursor_live w x i j key v :
    heap_closed (graph w) -> dict_consistent w ->
    cursor w (x,i) = Some (j,(key,v)) ->
    live (graph w) key /\ live (graph w) v.
  Proof.
    intros Hclosed Hdict. rewrite /cursor /= /stored_cells.
    destruct (dictionaries w !! x) as [[hdr xs]|] eqn:Hxs; last discriminate.
    intros Hnext. have [Hk Hv] := pair_in_refs _ _ _ (next_cell_member xs i j key v Hnext).
    have Hlive := dictionary_refs_live _ _ _ _ Hclosed (proj2 (Hdict _ _ _ Hxs)).
    exact (conj (Hlive _ Hk) (Hlive _ Hv)).
  Qed.

  (* No allocation, mutation or proxy operations are exposed by the read
     profile. Other models can reuse the cursor whenever their [positions]
     are these same cells. *)
  Definition tables : collection_model state Id Id := {|
    arrays := {|
      contents := λ family w, storage_contents family (sequence_part w);
      index_failure := λ _ _ _ _, False; release_item := λ _ _ _, False;
      commit_list := λ _ _ _ _, False
    |};
    entries := stored_entries;
    exact_dict := λ _ _, false;
    exact_array := λ _ _ _, false;
    materialize := λ _ _ _ _ _ _, False;
    new_dict := λ _ _ _, False;
    detach := λ _ _ _, False;
    drop_entries := λ _ _ _, False;
    build_set := λ _ _ _ _ _, False;
    set_elements := λ _ _ _, None
  |}.

  Variable unicode : Id -> bool.
  Variables invalid internal : Id.

  Definition string_key w key :=
    match graph w !! key with
    | Some (Some d) => unicode (class_id d)
    | _ => false
    end.

  Definition keyword_exception w x :=
    match stored_cells w x with Some _ => invalid | None => internal end.

  Definition readings : walk_model state Id Id := {|
    collections := tables;
    positions := stored_cells;
    positions_agree := stored_positions_agree;
    is_string := string_key;
    keyword_error := λ x w e final, e = keyword_exception w x /\ final = w;
    capabilities := λ w x slot, match slot with
      | DictFamily | MappingSubscript => bool_decide (is_Some (stored_cells w x))
      | _ => false
      end;
    list_or_tuple := λ w x, bool_decide (is_Some (payloads (sequence_part w) !! x));
    proxy_target := λ _ _, None;
    proxy_alloc := λ _ _ _ _, False;
    proxy_error := λ _ _ _ _, False
  |}.
End Cursor.

(* Changes to values are permitted between calls as long as key identities,
   order and holes all stay in place. This side condition rules out resizing
   or reentrant mutations which happen to leave the length unchanged. *)
Section Keys.
  Context {Id : Type}.
  Implicit Types (xs ys : cells Id) (i : Z).

  Definition positions_of_keys xs := map (option_map fst) xs.
  Definition successor (out : option (Z * (Id * Id))) :=
    option_map (λ p, (p.1,p.2.1)) out.

  Lemma scan_keys xs ys i :
    positions_of_keys xs = positions_of_keys ys ->
    successor (scan xs i) = successor (scan ys i).
  Proof.
    revert ys i. induction xs as [|[[k v]|] xs IH]; intros [|[[r u]|] ys] i;
      simpl; try discriminate; try done.
    - by intros [= -> _].
    - intros [= Heq]. by apply IH.
  Qed.

  Lemma cursor_keys xs ys i :
    positions_of_keys xs = positions_of_keys ys ->
    successor (dict_next xs i) = successor (dict_next ys i).
  Proof.
    intros Hkeys. rewrite /dict_next. destruct (i <? 0)%Z; first done.
    apply scan_keys. unfold positions_of_keys in *. by rewrite -!skipn_map Hkeys.
  Qed.

  Lemma replace_keys equal xs (key v resident old : Id) :
    find_cell equal key xs = Some (resident,old) ->
    positions_of_keys (put_cells equal true key v xs) = positions_of_keys xs.
  Proof.
    induction xs as [|[[r u]|] xs IH]; simpl; first discriminate.
    - destruct (equal r key); first done. intros H. by rewrite /= (IH H).
    - intros H. by rewrite /= (IH H).
  Qed.

  Lemma cursor_replace `{Countable Id} (w : dictionary_world Id) x key v resident old i :
    search_rows w x key = Some (resident,old) ->
    let after := result_world w x key (Some v) in
    successor (cursor after (x,i)) = successor (cursor w (x,i)).
  Proof.
    rewrite /search_rows /slots /stored_cells.
    destruct (dictionaries w !! x) as [[hdr xs]|] eqn:Hx; last discriminate.
    intros Hfound. have Hrow := result_rows w x key (Some v) hdr xs Hx.
    rewrite /cursor /= /stored_cells Hrow Hx /=.
    apply cursor_keys. exact (replace_keys identity_key _ _ _ _ _ Hfound).
  Qed.
End Keys.


Section Replacement.
  Context `{Countable Id}.
  Implicit Types (w : dictionary_world Id) (xs : cells Id) (key old v : Id).

  (* Replacing the next resident in the direct identity-table model
     changes what the caller will promote. The cursor and its physical
     upper bound can be reused. *)
  Lemma updated_at_cursor xs key old v i j :
    unique xs -> dict_next xs i = Some (j,(key,old)) ->
    let ys := put_cells identity_key true key v xs in
    length ys = length xs /\ dict_next ys i = Some (j,(key,v)).
  Proof.
    intros Hunique Hstep ys.
    pose proof (unique_found _ _ _ Hunique (next_cell_member _ _ _ _ _ Hstep)) as Hfound.
    have Hshape := replace_keys identity_key xs key v key old Hfound.
    split.
    - by apply (f_equal (@length _)) in Hshape; rewrite /positions_of_keys !length_map in Hshape.
    - have Hkeys := cursor_keys ys xs i Hshape. rewrite Hstep in Hkeys.
      destruct (dict_next ys i) as [[n [r y]]|] eqn:Hnext; last discriminate.
      injection Hkeys as -> ->.
      pose proof (unique_found _ _ _ (put_unique xs key v Hunique)
        (next_cell_member _ _ _ _ _ Hnext)) as Hnew.
      by rewrite put_installs in Hnew; injection Hnew as ->.
  Qed.

  Lemma changed_slots w x xs key v :
    stored_cells w x = Some xs ->
    stored_cells (result_world w x key (Some v)) x =
      Some (put_cells identity_key true key v xs).
  Proof.
    rewrite /stored_cells. destruct (dictionaries w !! x) as [[h ys]|] eqn:Hx; last discriminate.
    intros [= <-]. by rewrite (result_rows w x key (Some v) h ys Hx).
  Qed.
End Replacement.
