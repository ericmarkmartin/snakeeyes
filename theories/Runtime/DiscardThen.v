From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram EffectRefinement
  Ledger CacheLedger.

(* A successful result is released before the next operation. Its
   finalizer can mutate the world observed by the continuation. *)
Section Sequence.
  Context {W X B E : Type}.
  Definition discard (drop : X -> option E -> W -> W -> Prop) x : effect W unit E :=
    cleanup drop x (succeed tt).

  Definition followed (first : effect W X E) drop (next : effect W B E) :=
    chain first (λ x,chain (discard drop x) (λ _,next)).

  Definition run_after (f : EffectProgram.program W X E) release
      (g : EffectProgram.program W B E) :=
    EffectProgram.bind f (λ x,EffectProgram.bind (cleanup_with release x (ret tt)) (λ _,g)).

  Lemma follow_ok first next f release g :
    implements first f -> implements next g ->
    implements (followed first (released release) next) (run_after f release g).
  Proof.
    intros Hf Hg. apply bind_ok; first done.
    intros x. apply bind_ok; [apply cleanup_ok,ret_ok|by intros].
  Qed.

  Lemma follow_refines first drop next f release g :
    refines first f -> subrelease drop release -> refines next g ->
    refines (followed first drop next) (followed f release g).
  Proof.
    intros Hf Hd Hg. apply refines_chain; first done.
    intros x. apply refines_chain; [apply refines_cleanup; [done|apply refines_same]|by intros].
  Qed.
End Sequence.

Section Ledger.
  Context {S B : Type} `{Countable Id}.
  Local Notation give := (issued_roots Some).

  Lemma track_after (object : B -> option Id) first drop next f release g :
    tracks (S:=S) ∅ give first f -> consumes (λ x,{[+ x +]}) drop release ->
    tracks ∅ (issued_roots object) next g ->
    tracks ∅ (issued_roots object) (followed first drop next) (followed f release g).
  Proof.
    intros Hf Hd Hg. apply (track_chain _ give); [done| |done].
    intros x. apply (track_chain _ (issued_roots (λ _ : unit,None))).
    - apply (track_cleanup _ _ _ _ _ _ _ _ Hd),track_step. simpl. multiset_solver.
    - intros []. exact Hg.
    - done.
  Qed.
End Ledger.
