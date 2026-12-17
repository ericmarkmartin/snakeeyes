From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects VectorArguments ProductDrop
  ExtendLoan Ledger CacheLedger QuietEffect ExtendedVector.

Section Accounting.
  Context {S : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.
  Local Notation give := (issued_roots Some).
  Local Notation single := (λ x : Id,{[+ x +]} : gmultiset Id).
  Local Notation no := (λ _,None).
  Local Notation zero := (λ _ : nat,∅ : gmultiset Id).
  Variable p : profile S Id Id.
  Variable q : profile W Id Id.

  (* Each temporary tuple contributes a single root. Storage contributes
     none, even when it contains many references to the same object.
     Its allocation obligation is tracked separately by the Iris caller. *)
  Record links := {
    names : ∀ count,tracks ∅ give (create p count) (create q count);
    buffers : ∀ a name,tracks ∅ (issued_roots no) (place p a name) (place q a name);
    drop : consumes single (release p) (release q);
    dispose : consumes zero (free_live p) (free_live q)
  }.
  Variable Hlink : links.

  Definition held := both_roots single (opt_roots zero).

  Lemma track_acquire a :
    tracks ∅ (issue held) (acquire p a) (acquire q a).
  Proof.
    apply (track_extend _ single no).
    - apply (drop Hlink).
    - apply track_single,(names Hlink).
    - apply (buffers Hlink).
    - by intros n [count|].
  Qed.

  Theorem track_evaluate a f g :
    (∀ n,tracks ∅ give (f n) (g n)) ->
    tracks ∅ (issued_roots id) (evaluate p a f) (evaluate q a g).
  Proof.
    intros Huse. apply (track_scope held).
    - apply consume_both; [apply (drop Hlink)|].
      apply consume_optional,(dispose Hlink).
    - apply track_acquire.
    - intros [n [count|]].
      + apply track_optional,Huse.
      + by apply track_step.
  Qed.
End Accounting.
