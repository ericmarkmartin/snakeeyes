From Stdlib Require Import List ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace EffectProgram GuardProgram
  ReleaseProgram IteratorAcquisition Text CacheProgram CacheRunner CachePlain CachePair
  HookBody HookLedger HookFrame HookFetch HookProgram.
Import ListNotations.

Section Program.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Local Notation p := (cache_ops c).
  Local Notation src := (origin c).
  Local Notation drop := (CacheProgram.dispose p).
  Local Notation m := (public c).
  Local Notation next := EffectProgram.bind.
  Local Notation code A := (EffectProgram.program S A Id).

  Definition builtins b : code Id := λ s,
    if is_dict c s b then
      match get_item c b s with
      | (Raised e,t) => fail (replace_error c (b,e)) t
      | success => success
      end
    else get_attr c b s.

  Lemma builtins_ok b : implements (fetch m b) (builtins b).
  Proof.
    intros s. cbn [public fetch]. unfold effect_at,select,builtins.
    destruct (is_dict c s b); last done.
    have Hread := related_ok (get_item c b) s.
    destruct (get_item c b s) as [[f|e] t]; simpl in Hread.
    - by apply checked_at.
    - apply (replaced_at _ _ _ _ _ e t); [exact Hread|done|by intros].
  Qed.

  Definition lookup name :=
    next (CachePair.project (read p name)) (λ hit,
      match hit with
      | Some x => ret x
      | None => fail (missing_key c name)
      end).

  Lemma lookup_ok name : implements (refresh m name) (lookup name).
  Proof.
    apply bind_ok.
    - intros s. exact (find_plain p (spelling c) name s ∅).
    - intros [x|]; [apply ret_ok|apply fail_ok].
  Qed.

  Definition invoke a :=
    next (request c a)
      (λ x,next (cleanup_with drop x (ret tt)) (λ _,lookup (key a))).

  Lemma invoke_ok a : implements (run_hook m a) (invoke a).
  Proof.
    apply bind_ok; first apply related_ok.
    intros x. apply bind_ok; [apply cleanup_ok,ret_ok|intros []; apply lookup_ok].
  Qed.

  Definition protected name xs (pair : Id * Id) :=
    next (guard (drain drop) [pair.1;pair.2] (builtins pair.2)) (λ f,
      cleanup_with (drain drop) [pair.1;pair.2;f]
        (invoke (HookArgs f name pair.1 xs))).

  Lemma protected_ok name xs pair :
    implements (HookBody.protected m name xs pair) (protected name xs pair).
  Proof.
    apply bind_ok; [apply guard_all,builtins_ok|intros; apply cleanup_all,invoke_ok].
  Qed.

  Definition run_import name :=
    next (empty_list c) (λ xs,cleanup_with drop xs
      (next (run_pair (order src) drop (initial src tt) (follow src)) (protected name xs))).

  Theorem import_ok name : implements (import_name m name) (run_import name).
  Proof.
    apply bind_ok; first apply related_ok. intros xs.
    apply cleanup_ok,bind_ok; last apply protected_ok.
    apply pair_ok; [apply related_ok|intros; apply related_ok].
  Qed.

  Theorem counted_iff name s rs out t ts :
    import_name (counted c) name (s,rs) out (t,ts) ↔
      run_import name s = (out,t) ∧ ts = register rs (issued Some out).
  Proof.
    rewrite (name_iff _ _ (linked c)) (import_ok name s).
    destruct (run_import name s) as [r v]. simpl. split.
    - by intros [[-> ->] ->].
    - by intros [[= -> ->] ->].
  Qed.

  Variable decode : text -> code Id.
  Definition run_bytes input :=
    next (decode input) (λ name,cleanup_with drop name (run_import name)).

  Lemma bytes_ok input :
    implements (import_bytes m (λ a,related (decode a)) input) (run_bytes input).
  Proof.
    apply bind_ok; [apply related_ok|intros; apply cleanup_ok,import_ok].
  Qed.
End Program.
