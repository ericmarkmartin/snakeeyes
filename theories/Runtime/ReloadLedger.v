From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects CacheProgram Ledger CacheLedger
  StageLedger HookReload.

Section Accounting.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Local Notation give := (issued_roots Some).

  Lemma track_lookup_or (probe : effect S (option Id) Id) (find : effect W (option Id) Id)
      fallback load :
    tracks ∅ (issued_roots id) probe find -> tracks ∅ give fallback load ->
    tracks ∅ give (lookup_or probe fallback) (lookup_or find load).
  Proof.
    intros Hread Hload. apply (track_chain _ (issued_roots id)); [done| |done].
    intros [x|]; [by apply track_step|done].
  Qed.

  Variable p : profile S Id Id.
  Variable q : profile W Id Id.
  Record links := {
    read_key : tracks ∅ (issued_roots id) (read p (identifier p)) (read q (identifier q));
    fetch : tracks ∅ give (load p) (load q);
    invoke : ∀ a, tracks ∅ give (call p a) (call q a);
    dispose : consumes (λ x,{[+ x +]}) (release p) (release q)
  }.
  Variable Hok : links.

  Theorem track_reload obj : tracks ∅ give (reload p obj) (reload q obj).
  Proof.
    apply (track_chain _ give); last done.
    - exact (track_lookup_or _ _ _ _ (read_key Hok) (fetch Hok)).
    - intros lib. change (give (Returned lib)) with (∅ ⊎ {[+ lib +]} : gmultiset Id).
      rewrite left_id. exact (track_scoped _ _ _ _ _ _ _ (dispose Hok) (invoke Hok (obj,lib))).
  Qed.

  Theorem track_through key first make :
    tracks ∅ give (first key) (make key) ->
    tracks ∅ give (through p first key) (through q make key).
  Proof.
    intros Hfirst. apply (track_chain _ give); [done| |done].
    intros obj. change (give (Returned obj)) with (∅ ⊎ {[+ obj +]} : gmultiset Id).
    rewrite left_id. exact (track_scoped _ _ _ _ _ _ _ (dispose Hok) (track_reload obj)).
  Qed.
End Accounting.
