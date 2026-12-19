From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects CacheProgram EvalScene ExtendedScene
  ExtendedTrace CheckedProgram.

(* The fixture has a preallocated MemoryError. This is a service choice,
   stronger than the general reporting contract. *)
Definition diagnose (s : scene) := (memory_error,s).

Definition outcome k :=
  match result k with
  | Returned (Some y) => Returned y
  | Returned None => Raised memory_error
  | Raised e => Raised e
  end.

Lemma schedule k :
  CheckedProgram.run services diagnose (input k) (initial k) = (outcome k,final k).
Proof.
  rewrite (run_result services diagnose _ _ _ _ (ExtendedTrace.schedule k)).
  unfold outcome. by destruct (result k) as [[y|]|e].
Qed.

Lemma issued_same k : issued Some (outcome k) = issued id (result k).
Proof. unfold outcome. by destruct (result k) as [[y|]|e]. Qed.

Theorem exact k rs out u :
  counted services diagnose (input k) (initial k,rs) out u ↔
  out = outcome k ∧ u = (final k,final_roots k rs).
Proof.
  rewrite (CheckedProgram.exact services diagnose _ _ rs _ _ (schedule k)).
  by rewrite issued_same.
Qed.

Lemma allocation rs out u :
  counted services diagnose (input NoStorage) (initial NoStorage,rs) out u ↔
  out = Raised memory_error ∧ u = (final NoStorage,rs).
Proof. apply exact. Qed.

Lemma duplicate rs out u :
  counted services diagnose (input Duplicate) (initial Duplicate,rs) out u ↔
  out = Raised arity_error ∧ u = (final Duplicate,rs).
Proof. apply exact. Qed.

(* An arbitrary reporter receives the exact state after both releases.
   In particular, the adapter does not use the world seen at reserve. *)
Theorem start_after_cleanup report :
  CheckedProgram.run services report (input NoStorage) (initial NoStorage) =
    (Raised (report (final NoStorage)).1,(report (final NoStorage)).2).
Proof.
  by rewrite (run_result services report _ _ _ _ (ExtendedTrace.schedule NoStorage)).
Qed.
