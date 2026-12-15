From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace OnError Number Mutation
  SequenceStorage DictWalk DictStorage HashProbe DictUpdate IdentityTable.

(* One distinguished receiver, a reserved exception object for missing
   keys, deferred collection, and allocation that always succeeds.
   Every key in this fragment has identity equality and the same hash. *)
Section Storage.
  Context `{Countable Id} {maximum : Z}.
  Variable target exc : Id.
  Variable common : hash_value maximum.
  Local Notation state := (dictionary_world Id).
  Local Notation hash := (hash_value maximum).
  Implicit Types (w : state) (x key v : Id) (value : option Id) (xs : cells Id).

  Definition allowed w x := x = target /\
    exists header xs, dictionaries w !! x = Some (header,xs) /\ unique xs.

  Definition edit key value xs :=
    match value with
    | Some v => put_cells identity_key true key v xs
    | None => remove_cell identity_key key xs
    end.
  Definition install x key value w :=
    match dictionaries w !! x with
    | Some (header,xs) => put_dictionary w x header (edit key value xs)
    | None => w
    end.

  Definition empty_layout w x := bool_decide (slots w x = []).

  Definition updates : update_model state Id nat Id maximum := {|
    probes := direct exc common;
    writable := allowed;
    retain_pair := λ _ _ before after, after = before;
    empty_keys := empty_layout;
    add_entry := λ x key v _ w out after, out = Returned tt /\ after = install x key (Some v) w;
    change_entry := λ x resident _ value w after, after = install x resident value w;
    missing_key := λ _ w err after, err = exc /\ after = w;
    release := λ _ _ w after, after = w
  |}.

  Definition fallback : write_model state Id Id := {|
    is_unicode := λ _ _, False;
    is_dictionary := λ _ _, False;
    write_slots := λ _ _ _, false;
    write_effect := λ _ _ _ _ _ _ _, False
  |}.

  Definition writes := dictionary_writes updates fallback.

  Definition request w x key value : destination Id Id maximum :=
    if shortcut updates x value w then EmptyKeys common
    else Probed common (Returned (search_rows w x key)).

  Definition response w x key value : api_result unit Id :=
    match value,search_rows w x key with
    | None,None => Raised exc
    | _,_ => Returned tt
    end.

  Definition result_world w x key value :=
    match value,search_rows w x key with
    | None,None => w
    | Some v,Some (_,old) =>
        if bool_decide (v = old) then w else install x key value w
    | _,_ => install x key value w
    end.

  Lemma requested w x key value :
    search_at updates x key value w (request w x key value) w.
  Proof.
    rewrite /request. destruct (shortcut updates x value w) eqn:He.
    - apply empty_keys_at; [by intros|done].
    - apply (probed_at _ _ _ _ _ _ w); [by intros|done|apply table_at].
  Qed.

  Lemma empty_miss w x key value :
    shortcut updates x value w = true -> search_rows w x key = None.
  Proof.
    destruct value; last discriminate.
    change (empty_layout w x = true -> search_rows w x key = None).
    intros Hempty. apply bool_decide_eq_true in Hempty. by rewrite /search_rows Hempty.
  Qed.

  Lemma committed w x key value :
    effect_at (commit updates x key value (request w x key value)) w
      (response w x key value) (result_world w x key value).
  Proof.
    rewrite /request /response /result_world.
    destruct (shortcut updates x value w) eqn:He.
    - rewrite (empty_miss w x key value He). destruct value; [done|discriminate].
    - destruct (search_rows w x key) as [[resident old]|] eqn:Hlookup.
      + apply find_identity in Hlookup. subst resident.
        rewrite /commit /change. destruct value as [v|].
        * destruct (decide (v = old)) as [->|Hne].
          -- rewrite !bool_decide_true; done.
          -- rewrite !bool_decide_false; try done; congruence.
        * rewrite bool_decide_false; done.
      + destruct value; first done. intros out after. split.
        * by intros (err & -> & -> & ->).
        * intros [-> ->]. by exists exc.
  Qed.

  Lemma deferred items err w after :
    release_all (release updates) items err w after <-> after = w.
  Proof.
    induction items as [|y rest IH]; first done. split.
    - intros (mid & Hmid & Htail). change (mid = w) in Hmid. subst mid. by apply IH.
    - intros Heq. exists w. split; first done. by apply IH.
  Qed.

  Lemma write_exact w x key value :
    effect_at (write_call writes DictWrite x key value) w
      (response w x key value) (result_world w x key value).
  Proof.
    intros out after. rewrite dict_write_exact.
    apply (write_at _ _ _ _ _ w (request w x key value) w _ (result_world w x key value)).
    - by destruct value.
    - apply requested.
    - apply committed.
    - apply deferred.
  Qed.

  Lemma installed_rows w x key value header xs :
    dictionaries w !! x = Some (header,xs) ->
    dictionaries (install x key value w) !! x = Some (header,edit key value xs).
  Proof. intros Hx. by rewrite /install Hx /= lookup_insert_eq. Qed.

  Lemma result_rows w x key value header xs :
    dictionaries w !! x = Some (header,xs) ->
    dictionaries (result_world w x key value) !! x = Some (header,edit key value xs).
  Proof.
    intros Hx. rewrite /result_world /search_rows (known_slots _ _ _ _ Hx).
    destruct (find_cell identity_key key xs) as [[resident old]|] eqn:Hfound;
      destruct value as [v|]; try by apply installed_rows.
    - case_bool_decide as Hv; last by apply installed_rows.
      apply find_identity in Hfound as Hkey. subst resident old.
      by rewrite /edit (identical_update _ _ _ Hfound).
    - by rewrite /edit (remove_missing _ _ Hfound).
  Qed.

  Lemma result_valid w x key value :
    allowed w x -> allowed (result_world w x key value) x.
  Proof.
    intros [-> (header & xs & Hrow & Hunique)].
    split; first done. exists header,(edit key value xs).
    split; first by apply result_rows.
    destruct value; [by apply put_unique|by apply remove_unique].
  Qed.

  Lemma result_read w x key value :
    allowed w x ->
    search_rows (result_world w x key value) x key = option_map (λ v, (key,v)) value.
  Proof.
    intros [_ (header & xs & Hrow & Hunique)].
    have Hresult := result_rows _ _ key value _ _ Hrow.
    rewrite /search_rows (known_slots _ _ _ _ Hresult).
    destruct value; [apply put_installs|by apply remove_absent].
  Qed.

  Lemma set_then_remove w x key v :
    allowed w x ->
    let mid := result_world w x key (Some v) in
    let after := result_world mid x key None in
    response w x key (Some v) = Returned tt /\
    response mid x key None = Returned tt /\
    allowed after x /\ search_rows after x key = None /\
    response after x key None = Raised exc.
  Proof.
    intros Hvalid mid after.
    have Hmid := result_valid w x key (Some v) Hvalid.
    have Hgone : search_rows after x key = None := result_read mid x key None Hmid.
    have Hstored : search_rows mid x key = Some (key,v) := result_read w x key (Some v) Hvalid.
    rewrite /response Hstored Hgone. split; first done. split; first done.
    split; [by apply result_valid|done].
  Qed.
End Storage.
