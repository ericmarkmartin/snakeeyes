From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import base decidable.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Number Mutation Dictionary HashProbe.

Section Tables.
  Context {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Local Notation lookup := (table_lookup m).
  Local Notation view := (contents m).

  Definition projected_lookup kind (project : O * O -> O) x key :=
    chain (lookup kind x key) (λ pair, succeed (option_map project pair)).

  Definition resident_lookup kind := projected_lookup kind fst.
  Definition value_lookup := projected_lookup Dictionary snd.

  Lemma projected_error kind project x key w e after :
    projected_lookup kind project x key w (Raised e) after <->
    lookup kind x key w (Raised e) after.
  Proof.
    rewrite /projected_lookup chain_raised. split; last by left.
    intros [H|(pair & mid & _ & He & _)]; first done. discriminate.
  Qed.

  Lemma projected_at kind project x key w item after :
    effect_at (lookup kind x key) w (Returned item) after ->
    effect_at (projected_lookup kind project x key) w (Returned (option_map project item)) after.
  Proof. intros Hstep. by apply (chain_success_at _ _ item _ after); last intros. Qed.

  Lemma projected_active kind project x key w value after :
    projected_lookup kind project x key w (Returned (Some value)) after ->
    exists pair, active_pair (view kind after x) pair /\ value = project pair.
  Proof.
    rewrite /projected_lookup chain_returned.
    intros ([pair|] & mid & Hlookup & He & ->); last discriminate.
    injection He as ->. exists pair. split; last done. by eapply lookup_active; eassumption.
  Qed.

  Lemma value_active x key w value after :
    value_lookup x key w (Returned (Some value)) after ->
    exists resident, active_pair (view Dictionary after x) (resident,value).
  Proof.
    intros H. apply projected_active in H as ([k v] & Hactive & ->). by exists k.
  Qed.

  Variable data : table_model W O E.
  Definition probed_tables : table_model W O E := {|
    table_family := table_family data;
    mutable_set := mutable_set data;
    find_key := resident_lookup;
    remove_key := remove_key data;
    add_key := add_key data;
    empty_set := empty_set data;
    pop_key := pop_key data
  |}.

  Definition contains kind x key :=
    chain (resident_lookup kind x key) (λ hit, succeed (match hit with Some _ => true | None => false end)).

  Lemma contains_exact kind x key w out after :
    key_call probed_tables (ContainsKey kind) x key w out after <-> contains kind x key w out after.
  Proof.
    split.
    - intros Hcall. destruct Hcall as [final Hmiss|stored mid final Hhit ->|e final Hbad].
      + by exists (Returned None), final.
      + by exists (Returned (Some stored)), mid.
      + by exists (Raised e), final.
    - intros ([[resident|]|e] & mid & Hlookup & [-> ->]).
      + by eapply KeyHit; [exact Hlookup|done].
      + by apply KeyMissing.
      + by apply KeyError.
  Qed.

  Lemma discard_exact x key w out after :
    key_call probed_tables DiscardKey x key w out after <->
    chain (resident_lookup SetTable x key)
      (λ item, match item with
        | Some k => λ mid r last, r = Returned true /\ remove_key data x k mid last
        | None => succeed false
        end) w out after.
  Proof.
    split.
    - intros Hcall. destruct Hcall as [final Hmiss|stored mid final Hhit Hremove|e final Hbad].
      + by exists (Returned None), final.
      + by exists (Returned (Some stored)), mid.
      + by exists (Raised e), final.
    - intros ([[resident|]|e] & mid & Hlookup & Hstep).
      + destruct Hstep as [-> Hremove]. by eapply KeyHit; [exact Hlookup|exact Hremove].
      + destruct Hstep as [-> ->]. by apply KeyMissing.
      + destruct Hstep as [-> ->]. by apply KeyError.
  Qed.

  Variable is_key_error : E -> bool.
  Variable report clear : E -> W -> W -> Prop.

  (* PyDict_GetItem reports a hash failure, including KeyError.
     During probing it clears a KeyError from comparison silently.
     The public contract permits either effect for a KeyError. *)
  Definition suppress e w after :=
    report e w after \/ (is_key_error e = true /\ clear e w after).
  Definition probed_dictionary : dict_model W O E := {|
    dictionary := table_family data Dictionary;
    lookup_value := value_lookup;
    suppress_error := suppress
  |}.

  Definition comparison_suppression e := if is_key_error e then clear e else report e.


  Inductive legacy_get (x key : O) (w : W) : api_result (option O) E -> W -> Prop :=
  | LegacyResult item after : value_lookup x key w (Returned item) after ->
      legacy_get x key w (Returned item) after
  | LegacyHash e mid after : compute_hash m key w (Raised e) mid ->
      report e mid after -> legacy_get x key w (Returned None) after
  | LegacyComparison h ready e mid after :
      compute_hash m key w (Returned h) ready ->
      known_hash m Dictionary x key h ready (Raised e) mid ->
      comparison_suppression e mid after -> legacy_get x key w (Returned None) after.

  Lemma legacy_refines x key w out after :
    legacy_get x key w out after -> dict_get probed_dictionary Suppress x key w out after.
  Proof.
    intros Hget. destruct Hget as [item after Hitem|e mid after Hhash Hreport
        |h ready e mid after Hhash Hprobe Hdismiss].
    - by apply FoundOrAbsent.
    - apply (Suppressed _ _ _ _ _ e mid); first done.
      + apply projected_error. apply chain_raised. by left.
      + by left.
    - apply (Suppressed _ _ _ _ _ e mid); first done.
      + apply projected_error. apply chain_raised. right. by exists h, ready.
      + rewrite /comparison_suppression in Hdismiss.
        destruct (is_key_error e) eqn:Hkey; [by right|by left].
  Qed.

  Lemma report_hash_error x key w e mid :
    effect_at (compute_hash m key) w (Raised e) mid ->
    forall out after, legacy_get x key w out after <-> out = Returned None /\ report e mid after.
  Proof.
    intros Hhash out after. split.
    - intros Hlegacy. destruct Hlegacy as [item after Hitem|err first after Hrun Hreport
        |h ready err first after Hrun Hprobe Hdismiss].
      + apply chain_returned in Hitem as (pair & final & Hlookup & _).
        apply chain_returned in Hlookup as (h & ready & Hrun & _).
        apply Hhash in Hrun as [He _]. discriminate.
      + apply Hhash in Hrun as [He ->]. by injection He as ->.
      + apply Hhash in Hrun as [He _]. discriminate.
    - intros [-> Hreport]. eapply LegacyHash; [by apply Hhash|done].
  Qed.

  Lemma clear_comparison_key_error x key w h ready e mid :
    effect_at (compute_hash m key) w (Returned h) ready ->
    effect_at (known_hash m Dictionary x key h) ready (Raised e) mid ->
    is_key_error e = true ->
    forall out after, legacy_get x key w out after <-> out = Returned None /\ clear e mid after.
  Proof.
    intros Hhash Hprobe Hkey out after. split.
    - intros Hlegacy. destruct Hlegacy as [item after Hitem|err first after Hrun Hreport
        |v next err first after Hrun Hfind Hdismiss].
      + apply chain_returned in Hitem as (pair & final & Hlookup & _).
        apply chain_returned in Hlookup as (v & next & Hrun & Hfind).
        apply Hhash in Hrun as [He ->]. injection He as ->.
        apply Hprobe in Hfind as [He _]. discriminate.
      + apply Hhash in Hrun as [He _]. discriminate.
      + apply Hhash in Hrun as [He ->]. injection He as ->.
        apply Hprobe in Hfind as [He ->]. injection He as ->.
        by rewrite /comparison_suppression Hkey in Hdismiss.
    - intros [-> Hclear]. eapply LegacyComparison.
      + by apply Hhash.
      + by apply Hprobe.
      + by rewrite /comparison_suppression Hkey.
  Qed.
End Tables.
