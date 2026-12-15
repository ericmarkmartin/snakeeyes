From Stdlib Require Import ZArith List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectLoop Objects Number
  Calls Comparison ComparisonTrace Mutation IdentityTable ProbeOrder HashProbe TableLookup
  SequenceStorage DictWalk DictStorage SetInsertion SetAdd SetRemoval SetStorage SetPrefix
  LinearSet LinearSearch LinearAdd.

Section Clear.
  Context `{Countable Id}.
  Local Notation state := (set_world Id).
  Variable src : Id.
  Implicit Types (w : state) (x key resident : Id).

  Definition emptied w :=
    match dictionaries (mapping w) !! src with
    | Some (header,_) => SetWorld (put_dictionary (mapping w) src header []) (sets w)
    | None => w
    end.

  Lemma preserved w : sets (emptied w) = sets w.
  Proof. rewrite /emptied. by destruct (dictionaries (mapping w) !! src) as [[header xs]|]. Qed.

  Lemma same_table w x : table (emptied w) x = table w x.
  Proof. by rewrite /table /current /stored_set preserved. Qed.

  (* A concrete rich equality method clears its source dictionary.
     Returning a Boolean and raising the candidate are both possible.
     The comparison result object is internal to this specialization. *)
  Variable mode : option bool.
  Variable witness : Id.
  Definition comparisons : comparison_model state Id Id := {|
    identical := identity_key; truth_object := λ _, witness;
    not_implemented := witness; unicode_view := λ _ _, None;
    enter_comparison := succeed tt; prefer_reverse := λ _ _ _, false;
    try_compare := λ _ _ key w out after, out = match mode with Some _ =>
        Returned (Some witness) | None => Raised key end /\ after = emptied w;
    unsupported := λ _ _ _ _ _ _, False;
    truth_and_release := λ _, succeed (default false mode)
  |}.

  Definition answer key : api_result bool Id :=
    match mode with Some b => Returned b | None => Raised key end.

  Lemma clear_at w resident key : resident <> key ->
    effect_at (compare_bool comparisons Equal resident key) w (answer key) (emptied w).
  Proof.
    intros Hne. have Hshortcut : identity_shortcut comparisons Equal resident key = None.
    { by rewrite /identity_shortcut /= /identity_key (bool_decide_false _ Hne). }
    rewrite /answer. destruct mode as [b|] eqn:Hmode.
    - apply (interpreted_at _ _ _ _ _ w witness (emptied w) _ _ Hshortcut).
      + by intros.
      + intros out after. rewrite /attempt /comparisons /= Hmode. done.
      + intros out after. by rewrite /comparisons /= Hmode.
    - apply (interpreted_failure _ _ _ _ _ w _ _ Hshortcut); first by intros.
      intros out after. rewrite /attempt /comparisons /= Hmode. done.
  Qed.

  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Definition probes : probe_protocol state Id nat Id maximum := {|
    order := linear; contents := λ _, table; compute_hash := λ _, succeed common;
    comparison := comparisons; local_equal := λ _ _ _ _, None;
    release_key := λ _ _ w after, after = w
  |}.

  Definition single key := linked (empty_table 0) (Unused 0) key common.
  Definition both resident key := linked (single resident) (Unused 1) key common.
  Local Notation start := ((0%nat,None) : set_cursor nat).
  Local Notation next := ((1%nat,None) : set_cursor nat).
  Local Notation step x key := (insertion_step probes x key common).
  Local Notation lookup x key := (search probes x key common).

  Lemma vacant_at w x key :
    table w x = empty_table 0 ->
    effect_at (lookup x key) w (Returned (Some (Unused 0))) w.
  Proof.
    intros Hempty. have Hplan : inspect_slot probes x key common start w =
      Direct (inr (Some (Unused 0))) by rewrite /inspect_slot /= Hempty.
    have Hstep := direct_at _ _ _ _ _ _ _ Hplan.
    exact (iterate_at _ _ _ _ _ Hstep).
  Qed.

  Lemma compare_plan w x resident key :
    table w x = single resident -> resident <> key ->
    inspect_slot probes x key common start w = Compare 0 0 resident.
  Proof.
    intros Htable Hne. rewrite /inspect_slot /plan /= Htable.
    by rewrite /single /= /inspect_entry /= Z.eqb_refl (bool_decide_false _ Hne) Htable.
  Qed.

  Lemma continue_at w x resident key :
    table w x = single resident ->
    review probes x common start 0 0 resident false (emptied w) = inl next /\
    effect_at (step x key next) (emptied w) (Returned (inr (Some (Unused 1)))) (emptied w).
  Proof.
    intros Htable.
    have Hcurrent : current_entry probes SetTable x (emptied w) 0 0 resident =
        Some (HashEntry resident (hash_Z common) (Some resident)).
    { apply current_exact. by rewrite /= same_table Htable. }
    split.
    - by rewrite /review Hcurrent.
    - apply direct_at. by rewrite /inspect_slot /= same_table Htable.
  Qed.

  Definition decision key : api_result (option set_slot) Id :=
    match mode with
    | Some true => Returned None
    | Some false => Returned (Some (Unused 1))
    | None => Raised key
    end.

  Lemma collision_at w x resident key :
    table w x = single resident -> resident <> key ->
    effect_at (lookup x key) w (decision key) (emptied w).
  Proof.
    intros Htable Hne.
    have Hplan := compare_plan _ _ _ _ Htable Hne.
    have Hcmp := clear_at w _ _ Hne.
    rewrite /answer in Hcmp. rewrite /decision. destruct mode as [[|]|] eqn:Hmode.
    - have Hstep := compare_at probes x key common start w 0 0 resident _ (emptied w) (emptied w) Hplan Hcmp ltac:(by intros).
      exact (iterate_at _ _ _ _ _ Hstep).
    - have Hstep := compare_at probes x key common start w 0 0 resident _ (emptied w) (emptied w) Hplan Hcmp ltac:(by intros).
      destruct (continue_at w x resident key Htable) as [Hcontinue Htail].
      rewrite Hcontinue in Hstep. intros out after.
      etransitivity; first exact (iterate_at _ _ _ _ _ Hstep out after).
      exact (iterate_at _ _ _ _ _ Htail out after).
    - have Hstep := comparison_failed probes x key common start w 0 0 resident key (emptied w) (emptied w) Hplan Hcmp ltac:(by intros).
      exact (iterate_at _ _ _ _ _ Hstep).
  Qed.

  Definition accept key : api_result unit Id :=
    match mode with Some _ => Returned tt | None => Raised key end.
  Definition initial w x resident := staged w x resident common (Unused 0).
  Definition final w x key :=
    match mode with
    | Some false => staged (emptied w) x key common (Unused 1)
    | _ => emptied w
    end.
  Local Notation insert := (after_hash probes backend).

  Lemma vacant_insert w x resident :
    registered w x -> table w x = empty_table 0 ->
    effect_at (insert x resident common) w (Returned tt) (initial w x resident).
  Proof.
    intros Hreg Hempty out after.
    rewrite (search_at _ _ _ _ _ _ _ _ (vacant_at w x resident Hempty)).
    have Hcommit := committed common witness w x resident common (Unused 0) Hreg out after.
    by rewrite /updated /request Hempty in Hcommit.
  Qed.

  Lemma collision_insert w x resident key :
    registered w x -> table w x = single resident -> resident <> key ->
    effect_at (insert x key common) w (accept key) (final w x key).
  Proof.
    intros Hreg Htable Hne out after.
    rewrite (search_at _ _ _ _ _ _ _ _ (collision_at w x resident key Htable Hne)).
    rewrite /decision /accept /final. destruct mode as [[|]|]; try done.
    have Hused : registered (emptied w) x by rewrite /registered preserved.
    have Hcommit := committed common witness (emptied w) x key common (Unused 1) Hused out after.
    by rewrite /updated /request same_table Htable in Hcommit.
  Qed.

  Lemma first_slot w x resident :
    table w x = empty_table 0 ->
    choice common w x resident common = Some (Unused 0) /\
    request w x resident common (Unused 0) = None.
  Proof. intros Hempty. by rewrite /choice /request Hempty. Qed.

  Lemma second_slot w x resident key :
    table w x = single resident -> resident <> key ->
    choice common w x key common = Some (Unused 1) /\
    request w x key common (Unused 1) = None.
  Proof.
    intros Htable Hne. rewrite /choice /request Htable. split; last done.
    have Hview : SetPrefix.view (single resident) = [Some resident] by done.
    by rewrite Hview /= /hit Z.eqb_refl /identity_key (bool_decide_false _ Hne).
  Qed.

  Lemma initialized w x resident :
    valid common x w x -> table w x = empty_table 0 ->
    valid common x (initial w x resident) x /\ table (initial w x resident) x = single resident.
  Proof.
    intros Hvalid Hempty. destruct (first_slot _ _ resident Hempty) as [Hchoice Hrequest].
    have Hgood := proj1 (updated_members common x _ _ _ _ Hvalid Hchoice).
    rewrite /updated Hrequest in Hgood. split; first exact Hgood.
    rewrite /initial /staged /overwrite /table (written _ _ _ (proj1 (proj2 Hvalid))).
    by rewrite -/(table w x) Hempty.
  Qed.

  Lemma cleared_valid w x :
    valid common x w x -> valid common x (emptied w) x.
  Proof. by rewrite /valid /registered same_table preserved. Qed.

  Definition residents resident key :=
    match mode with Some false => [resident;key] | _ => [resident] end.

  Lemma final_members w x resident key :
    registered w x -> table w x = single resident ->
    members (table (final w x key) x) = residents resident key.
  Proof.
    intros Hreg Htable. have Hused : registered (emptied w) x by rewrite /registered preserved.
    rewrite /final /residents. destruct mode as [[|]|]; try by rewrite same_table Htable.
    rewrite /staged /overwrite /table (written _ _ _ Hused).
    by rewrite -/(table (emptied w) x) same_table Htable.
  Qed.
End Clear.
