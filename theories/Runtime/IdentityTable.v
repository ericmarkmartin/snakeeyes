From Stdlib Require Import ZArith Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Calls Mutation
  DictWalk DictStorage ProbeOrder HashProbe ProbeStorage.

(* A small alternative hash-table implementation. Every key has the
   same valid hash. Probing is linear from bucket zero, local equality
   is identity, and the bucket after the last physical row is empty. *)
Definition linear : probe_order nat := {|
  initial := λ _ _ _, 0;
  advance := λ _ _ i, S i;
  at_bucket := Z.of_nat
|}.

Definition identity_key {O} `{EqDecision O} (a b : O) := bool_decide (a = b).

Section Table.
  Context `{Countable Id} {maximum : Z}.
  Variable default : Id.
  Variable common : hash_value maximum.
  Local Notation state := (dictionary_world Id).
  Implicit Types (w : state) (x key : Id) (xs : cells Id).

  Definition slots w x := match stored_cells w x with Some xs => xs | None => [] end.
  Definition linear_index xs n :=
    let i := Z.to_nat n in
    match xs !! i with
    | Some (Some _) => Occupied i
    | Some None => DeletedBucket
    | None => EmptyBucket
    end.

  Definition layout xs :=
    combined 0 (Z.of_nat (S (length xs))) (linear_index xs) (λ _, hash_Z common) xs.

  (* All collisions are resolved locally. The comparison protocol is
     unreachable, including for an unsuccessful query. *)
  Definition inaccessible : comparison_model state Id Id := {|
    identical := identity_key;
    truth_object := λ _, default;
    not_implemented := default;
    unicode_view := λ _ _, None;
    enter_comparison := λ _ _ _, False;
    prefer_reverse := λ _ _ _, false;
    try_compare := λ _ _ _ _ _ _, False;
    unsupported := λ _ _ _ _ _ _, False;
    truth_and_release := λ _ _ _ _, False
  |}.

  Definition direct : probe_protocol state Id nat Id maximum := {|
    order := linear;
    contents := λ _ w x, layout (slots w x);
    compute_hash := λ _, succeed common;
    comparison := inaccessible;
    local_equal := λ _ _ resident key, Some (identity_key resident key);
    release_key := λ _ _ w after, after = w
  |}.

  Definition search_rows w x key := find_cell identity_key key (slots w x).

  Lemma known_slots w x header xs :
    dictionaries w !! x = Some (header,xs) -> slots w x = xs.
  Proof. intros Hx. by rewrite /slots /stored_cells Hx. Qed.

  Lemma step_plan w x key h pos :
    plan direct Dictionary x key h pos w =
      match slots w x !! pos with
      | Some (Some (resident,old)) =>
          if identity_key resident key then Immediate (inr (Some (resident,old)))
          else Immediate (inl (S pos))
      | Some None => Immediate (inl (S pos))
      | None => Immediate (inr None)
      end.
  Proof.
    rewrite /plan /= /linear_index Nat2Z.id /combined_row.
    destruct (slots w x !! pos) as [[[r v]|]|] eqn:Hrow; try done.
    rewrite /inspect_entry /= Hrow /= /identity_key. case_bool_decide; first done.
    by destruct (Z.eqb (hash_Z common) (hash_Z h)).
  Qed.

  Lemma scan_at w x key h pos xs :
    drop pos (slots w x) = xs ->
    effect_at (probe direct Dictionary x key h pos) w
      (Returned (find_cell identity_key key xs)) w.
  Proof.
    revert pos. induction xs as [|[[r v]|] xs IH]; intros pos Htail out after;
      have Hrow := lookup_drop (slots w x) pos 0;
      rewrite Nat.add_0_r Htail in Hrow;
      have Hstep := step_plan w x key h pos;
      rewrite -Hrow /= in Hstep.
    - by rewrite (probe_at _ _ _ _ _ _ _ _ _ (immediate_at _ _ _ _ _ _ _ _ Hstep)).
    - destruct (identity_key r key) eqn:Hr.
      + rewrite (probe_at _ _ _ _ _ _ _ _ _ (immediate_at _ _ _ _ _ _ _ _ Hstep)).
        by rewrite /= Hr.
      + rewrite (probe_at _ _ _ _ _ _ _ _ _ (immediate_at _ _ _ _ _ _ _ _ Hstep)).
        rewrite /= Hr. apply IH. replace (S pos) with (pos + 1) by lia. by rewrite -drop_drop Htail.
    - rewrite (probe_at _ _ _ _ _ _ _ _ _ (immediate_at _ _ _ _ _ _ _ _ Hstep)).
      apply IH. replace (S pos) with (pos + 1) by lia. by rewrite -drop_drop Htail.
  Qed.

  Lemma direct_at w x key h :
    effect_at (known_hash direct Dictionary x key h) w
      (Returned (search_rows w x key)) w.
  Proof. apply scan_at. done. Qed.

  Lemma table_at w x key :
    effect_at (table_lookup direct Dictionary x key) w
      (Returned (search_rows w x key)) w.
  Proof.
    apply (chain_success_at _ _ common _ w); first by intros. apply direct_at.
  Qed.

  Lemma no_collision w x key h pos stamp i resident :
    plan direct Dictionary x key h pos w ≠ CompareResident stamp i resident.
  Proof.
    rewrite step_plan. destruct (slots w x !! pos) as [[[k v]|]|]; try discriminate.
    destruct (identity_key k key); discriminate.
  Qed.
End Table.


Section Rows.
  Context {Id : Type} `{EqDecision Id}.
  Implicit Types (xs : cells Id) (key resident v old : Id).

  Definition keys xs := fst <$> live_entries xs.
  Definition unique xs := NoDup (keys xs).

  Lemma find_identity xs key resident old :
    find_cell identity_key key xs = Some (resident,old) -> resident = key.
  Proof.
    intros Hfind. apply found_resident in Hfind as [Heq _].
    by apply bool_decide_eq_true in Heq.
  Qed.

  Lemma member_key xs key v :
    (key,v) ∈ live_entries xs -> key ∈ keys xs.
  Proof. intros Hmember. apply list_elem_of_fmap. by exists (key,v). Qed.

  Lemma unique_found xs key v :
    unique xs -> (key,v) ∈ live_entries xs ->
    find_cell identity_key key xs = Some (key,v).
  Proof.
    rewrite /unique /keys.
    induction xs as [|[[k y]|] xs IH]; simpl; first by rewrite elem_of_nil.
    - rewrite NoDup_cons elem_of_cons /identity_key.
      intros [Hnew Htail] [[= -> ->]|Hmember].
      + by rewrite bool_decide_true.
      + case_bool_decide as Heq.
        * subst k. exfalso. apply Hnew. by eapply member_key.
        * by apply IH.
    - exact IH.
  Qed.

  Lemma missing_absent xs key :
    find_cell identity_key key xs = None <-> key ∉ keys xs.
  Proof.
    rewrite /keys. induction xs as [|[[k v]|] xs IH]; simpl.
    - rewrite elem_of_nil. naive_solver.
    - rewrite elem_of_cons /identity_key. case_bool_decide as Heq.
      + split; [discriminate|intros H; exfalso; apply H; by left].
      + rewrite IH. naive_solver.
    - exact IH.
  Qed.

  Lemma put_identity_keys xs key v :
    keys (put_cells identity_key true key v xs) =
      if bool_decide (key ∈ keys xs) then keys xs else keys xs ++ [key].
  Proof.
    induction xs as [|[[k y]|] xs IH]; first done.
    - change (keys (if identity_key k key then Some (k,v) :: xs
        else Some (k,y) :: put_cells identity_key true key v xs) =
        if bool_decide (key ∈ k :: keys xs) then k :: keys xs else k :: keys xs ++ [key]).
      destruct (identity_key k key) eqn:Heq.
      + apply bool_decide_eq_true in Heq. subst k.
        have Hmem : key ∈ key :: keys xs by rewrite elem_of_cons; auto.
        by rewrite (bool_decide_true _ Hmem).
      + apply bool_decide_eq_false in Heq.
        change (k :: keys (put_cells identity_key true key v xs) =
          if bool_decide (key ∈ k :: keys xs) then k :: keys xs else k :: keys xs ++ [key]).
        rewrite IH. clear IH. case_bool_decide as Ha; case_bool_decide as Hb;
          rewrite ?elem_of_cons in Ha; rewrite ?elem_of_cons in Hb; naive_solver.
    - exact IH.
  Qed.

  Lemma put_unique xs key v :
    unique xs -> unique (put_cells identity_key true key v xs).
  Proof.
    rewrite /unique put_identity_keys. case_bool_decide as H; first done.
    intros Hxs. rewrite NoDup_app. split; first done. split.
    - intros k Hk. rewrite elem_of_cons elem_of_nil. naive_solver.
    - rewrite NoDup_cons elem_of_nil. split; [tauto|constructor].
  Qed.

  Lemma remove_keys xs key resident :
    resident ∈ keys (remove_cell identity_key key xs) -> resident ∈ keys xs.
  Proof.
    rewrite /keys. induction xs as [|[[k v]|] xs IH]; simpl; try done.
    destruct (identity_key k key); simpl; rewrite !elem_of_cons; tauto.
  Qed.

  Lemma remove_unique xs key :
    unique xs -> unique (remove_cell identity_key key xs).
  Proof.
    rewrite /unique /keys. induction xs as [|[[k v]|] xs IH]; simpl; try done.
    rewrite NoDup_cons. intros [Hfresh Htail]. destruct (identity_key k key); first done.
    rewrite /= NoDup_cons. split; last by apply IH.
    intros Hk. apply Hfresh. by eapply remove_keys.
  Qed.

  Lemma remove_absent xs key :
    unique xs -> find_cell identity_key key (remove_cell identity_key key xs) = None.
  Proof.
    rewrite /unique /keys. induction xs as [|[[k v]|] xs IH]; simpl; try done.
    rewrite NoDup_cons. intros [Hfresh Htail]. destruct (identity_key k key) eqn:Heq.
    - apply bool_decide_eq_true in Heq. subst k. by apply missing_absent.
    - rewrite /= Heq. by apply IH.
  Qed.

  Lemma put_installs xs key v :
    find_cell identity_key key (put_cells identity_key true key v xs) = Some (key,v).
  Proof.
    induction xs as [|[[k y]|] xs IH]; simpl; last done.
    - by rewrite /identity_key bool_decide_true.
    - destruct (identity_key k key) eqn:Heq; simpl; rewrite Heq; last done.
      apply bool_decide_eq_true in Heq. by subst k.
  Qed.

  Lemma identical_update xs key v :
    find_cell identity_key key xs = Some (key,v) ->
    put_cells identity_key true key v xs = xs.
  Proof.
    induction xs as [|[[k y]|] xs IH]; simpl; first discriminate.
    - destruct (identity_key k key); first by intros [= -> ->].
      intros Hfind. by rewrite (IH Hfind).
    - intros Hfind. by rewrite (IH Hfind).
  Qed.

  Lemma remove_missing xs key :
    find_cell identity_key key xs = None -> remove_cell identity_key key xs = xs.
  Proof.
    induction xs as [|[[k v]|] xs IH]; simpl; first done.
    - destruct (identity_key k key); first discriminate. intros Hfind. by rewrite (IH Hfind).
    - intros Hfind. by rewrite (IH Hfind).
  Qed.
End Rows.
