From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram Ledger CacheLedger StageLedger.

(* Counterpart of Iris.DecodedLoan.decoded. A call produces one owned
   value. The consumer borrows it until it returns or raises. The next
   operation can therefore observe any effects of releasing that value. *)
Section Scope.
  Context {W A B E : Type}.
  Definition scoped (first : effect W A E) (next : A -> effect W B E)
      (drop : A -> option E -> W -> W -> Prop) :=
    chain first (λ x,cleanup drop x (next x)).

  Definition run_scoped (first : program W A E) (next : A -> program W B E)
      (drop : A -> option E -> W -> W) :=
    EffectProgram.bind first (λ x,cleanup_with drop x (next x)).

  Lemma scoped_ok first next f g drop :
    implements first f -> (∀ x,implements (next x) (g x)) ->
    implements (scoped first next (released drop)) (run_scoped f g drop).
  Proof.
    intros Hf Hg. apply bind_ok; [done|intros x; by apply cleanup_ok].
  Qed.
End Scope.

Section Counts.
  Context {S B : Type} `{Countable Id}.
  Local Notation W := (S * gmultiset Id)%type.

  Lemma track_scoped_call (return_ref : B -> option Id)
      first (next : Id -> effect S B Id) drop f (g : Id -> effect W B Id) release :
    consumes (λ x,{[+ x +]}) drop release ->
    tracks ∅ (issued_roots Some) first f ->
    (∀ x, tracks ∅ (issued_roots return_ref) (next x) (g x)) ->
    tracks ∅ (issued_roots return_ref) (scoped first next drop) (scoped f g release).
  Proof.
    intros Hd Hf Hg. apply (track_chain _ (issued_roots Some)); [exact Hf| |done].
    intros x. change (issued_roots Some (Returned x)) with
      (∅ ⊎ {[+ x +]} : gmultiset Id). rewrite left_id.
    exact (track_scoped _ _ _ _ _ _ _ Hd (Hg x)).
  Qed.
End Counts.
