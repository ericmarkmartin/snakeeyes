From Stdlib Require Import ZArith List ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace DictWalk DictStorage GraphCursor.

Section Keys.
  Context {W O E : Type}.
  Variable model : walk_model W O E.
  Variable w : W.

  Definition keys_match (pairs : list (O * O)) :=
    forallb (λ kv, is_string model w kv.1) pairs.

  Lemma accepts pairs :
    keys_match pairs = true <-> forall k v, (k,v) ∈ pairs -> is_string model w k = true.
  Proof.
    rewrite /keys_match forallb_forall. split.
    - intros Hall k v Hin. apply (Hall (k,v)). by apply list_elem_of_In.
    - intros Hall [k v] Hin. apply (Hall k v). by apply list_elem_of_In.
  Qed.

  (* The first offending pair suffices. Values and all subsequent keys
     are irrelevant to this result. *)
  Lemma rejects pairs :
    keys_match pairs = false <->
    exists before k v after, pairs = before ++ (k,v) :: after /\
      keys_match before = true /\ is_string model w k = false.
  Proof.
    split.
    - induction pairs as [|[k v] tail IH]; first discriminate.
      rewrite /keys_match /=. destruct (is_string model w k) eqn:Hk.
      + intros Htail. destruct (IH Htail) as (before & r & u & after & -> & Hok & Hr).
        exists ((k,v) :: before),r,u,after. split; first done.
        by rewrite /keys_match /= Hk.
      + intros _. by exists [],k,v,tail.
    - intros (before & k & v & after & -> & Hok & Hk).
      by rewrite /keys_match forallb_app /= Hk andb_false_r.
  Qed.
End Keys.

Section Verdict.
  Context `{Countable Id}.
  Variable unicode : Id -> bool.
  Variables invalid internal : Id.
  Local Notation model := (readings unicode invalid internal).
  Local Notation state := (dictionary_world Id).
  Implicit Types (w : state) (x : Id).

  Definition allowance w x := option_map (λ xs, S (length xs)) (stored_cells w x).
  Definition verdict w x : api_result unit Id :=
    match stored_cells w x with
    | None => Raised internal
    | Some xs =>
        if keys_match model w (live_entries xs) then Returned tt else Raised invalid
    end.

  Lemma verdict_at w x :
    effect_at (validate_keywords model x) w (verdict w x) w.
  Proof.
    intros out after.
    rewrite /validate_keywords /valid_keywords /verdict /keyword_exception /= /keys_match.
    destruct (stored_cells w x) as [xs|] eqn:Hxs.
    - destruct (forallb _ _) eqn:Hok; first done.
      rewrite /keyword_exception Hxs. split.
      + by intros (e & -> & -> & ->).
      + intros [-> ->]. by exists invalid.
    - rewrite /keyword_exception Hxs. split.
      + by intros (e & -> & -> & ->).
      + intros [-> ->]. by exists internal.
  Qed.

  Lemma accepted w x xs :
    stored_cells w x = Some xs ->
    (forall k v, (k,v) ∈ live_entries xs -> string_key unicode w k = true) ->
    verdict w x = Returned tt.
  Proof.
    intros Hx Hkeys. rewrite /verdict Hx.
    by rewrite (proj2 (accepts model w (live_entries xs)) Hkeys).
  Qed.
End Verdict.
