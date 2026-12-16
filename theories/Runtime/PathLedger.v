From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects QuietEffect Ledger CacheLedger
  ScopedCall PathDecode.

Section Accounting.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.
  Local Notation give := (issued_roots Some).
  Local Notation optional := (issued_roots id).
  Variable p : profile S Id Id.
  Variable q : profile W Id Id.

  Record links := {
    decode_bytes : ∀ raw,tracks ∅ give (filesystem p raw) (filesystem q raw);
    resolve : tracks ∅ give (external p) (external q);
    infer_source : ∀ a,tracks ∅ give (infer p a) (infer q a);
    dismiss : ∀ e s rs t more,clear q e (s,rs) (t,more) ↔ clear p e s t ∧ more = rs;
    drop : consumes (λ x,{[+ x +]}) (release p) (release q)
  }.
  Variable Hlink : links.

  Lemma track_decode path :
    tracks ∅ optional (decode p path) (decode q path).
  Proof.
    destruct path as [raw|].
    - apply track_optional,(decode_bytes Hlink).
    - by apply track_step.
  Qed.

  Lemma track_guess cached :
    tracks ∅ optional (guess p cached) (guess q cached).
  Proof.
    apply track_catch; first exact (dismiss Hlink).
    apply track_scoped_call; [apply (drop Hlink)|apply (resolve Hlink)|].
    intros ext. apply (infer_source Hlink).
  Qed.

  Theorem track_source a : tracks ∅ optional (source p a) (source q a).
  Proof.
    destruct a as [[raw|] [cached|]]; cbn [source fst snd];
      first [apply track_decode|apply track_guess].
  Qed.
End Accounting.
