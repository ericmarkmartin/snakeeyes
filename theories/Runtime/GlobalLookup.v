From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Dictionary Operators OperatorPhase.
Require SnakeEyes.Runtime.FrameScopes.

Definition namespace_case {A} (globals builtins : A) space :=
  match space with FrameScopes.Globals => globals | FrameScopes.Builtins => builtins end.

Definition global_order := [FrameScopes.Globals; FrameScopes.Builtins].

Section Search.
  Context {W Id E : Type}.
  Implicit Types (read : Id -> effect W (option Id) E)
    (other : Id -> effect W Id E) (name : Id).

  (* Absence alone falls through. A lookup error, including an error
     from __hash__ or __eq__, is an exceptional exit of this search. *)
  Definition search read other name :=
    chain (read name) (fun found =>
      match found with Some x => succeed x | None => other name end).

  Lemma found_at read other name w x after :
    effect_at (read name) w (Returned (Some x)) after ->
    effect_at (search read other name) w (Returned x) after.
  Proof. intros Hhit. eapply chain_success_at; first exact Hhit. by intros out next. Qed.

  Lemma missed_at read other name w mid out after :
    effect_at (read name) w (Returned None) mid ->
    (search read other name w out after <-> other name mid out after).
  Proof. intros Hmiss. unfold search. by rewrite (chain_at _ _ _ _ _ Hmiss). Qed.

  Lemma lookup_error_at read other name w e after :
    effect_at (read name) w (Raised e) after ->
    effect_at (search read other name) w (Raised e) after.
  Proof. intros Herr. by apply chain_error_at. Qed.

  Lemma search_step read other name w out after :
    search read other name w out after <->
    or_else (read name) (other name) w out after.
  Proof.
    split.
    - intros ([[x|]|e] & mid & Hread & Hnext).
      + destruct Hnext as [-> ->]. left. by exists x.
      + right. right. by exists mid.
      + destruct Hnext as [-> ->]. right. left. by exists e.
    - intros [(x & -> & Hhit)|[(e & -> & Herr)|(mid & Hmiss & Hnext)]].
      + by exists (Returned (Some x)), after.
      + by exists (Raised e), after.
      + by exists (Returned None), mid.
  Qed.

  Variable globals builtins : Id -> effect W (option Id) E.
  Variable missing : Id -> W -> E -> W -> Prop.
  Definition resolve_name :=
    search globals (search builtins (fun name => reject (missing name))).

  (* Use the same ordered search as slot selection. Only a missing
     binding continues to the next dictionary. *)
  Lemma name_phase name w out after :
    resolve_name name w out after <->
    phase (namespace_case (globals name) (builtins name)) global_order w
      (reject (missing name)) out after.
  Proof.
    rewrite /resolve_name /global_order phase_step search_step /or_else /=.
    apply or_iff_compat_l, or_iff_compat_l. f_equiv. intros mid.
    rewrite phase_step search_step /or_else /=.
    apply and_iff_compat_l, or_iff_compat_l, or_iff_compat_l. f_equiv.
    intros last. by rewrite phase_empty.
  Qed.

  Lemma global_value name w x after :
    effect_at (globals name) w (Returned (Some x)) after ->
    effect_at (resolve_name name) w (Returned x) after.
  Proof. apply found_at. Qed.

  Lemma builtin_value name w mid x after :
    effect_at (globals name) w (Returned None) mid ->
    effect_at (builtins name) mid (Returned (Some x)) after ->
    effect_at (resolve_name name) w (Returned x) after.
  Proof.
    intros Hg Hb out next. unfold resolve_name. rewrite (missed_at _ _ _ _ _ _ _ Hg).
    by apply found_at.
  Qed.

  Lemma unbound name w mid final out after :
    effect_at (globals name) w (Returned None) mid ->
    effect_at (builtins name) mid (Returned None) final ->
    (resolve_name name w out after <-> reject (missing name) final out after).
  Proof.
    intros Hg Hb. unfold resolve_name.
    by rewrite (missed_at _ _ _ _ _ _ _ Hg) (missed_at _ _ _ _ _ _ _ Hb).
  Qed.
End Search.

Section Dictionaries.
  Context {W Id E : Type}.
  Variable m : dict_model W Id E.
  Variable globals builtins : Id.
  Variable missing : Id -> W -> E -> W -> Prop.

  Definition from_dictionaries :=
    resolve_name (lookup_value m globals) (lookup_value m builtins) missing.

  Lemma checked_global key w out after :
    from_dictionaries key w out after <->
      resolve_name (dict_get m Checked globals) (dict_get m Checked builtins)
        missing key w out after.
  Proof.
    unfold from_dictionaries, resolve_name, search, chain. split.
    all: intros (r & next & Hread & Hcont); exists r, next; split;
      [by apply (checked_lookup _ _ _ _ _ _ _ eq_refl)|].
    all: destruct r as [[v|]|e]; try done;
      destruct Hcont as (r & final & Hread' & Hcont); exists r, final; split;
      [by apply (checked_lookup _ _ _ _ _ _ _ eq_refl)|done].
  Qed.
End Dictionaries.
