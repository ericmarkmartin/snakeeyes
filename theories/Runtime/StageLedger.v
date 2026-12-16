From Stdlib Require Import ssreflect.
From stdpp Require Import gmultiset.
From SnakeEyes.Runtime Require Import Result Effects OnError CacheProgram Ledger CacheLedger.

(* Counted counterpart of the loan stages. Saved occurrences can alias
   the input, the newly acquired resource or the result. *)
Section Stages.
  Context {S B : Type} `{Countable Id}.
  Local Notation W := (world S Id).
  Local Notation roots := (gmultiset Id).
  Variable after : api_result B Id -> roots.

  Lemma track_scoped {O} (items : O -> roots) release drop x
      (plain : effect S B Id) (counted : effect W B Id) :
    consumes items release drop -> tracks ∅ after plain counted ->
    tracks (items x) after (cleanup release x plain) (cleanup drop x counted).
  Proof.
    intros Hd Hf. apply (track_cleanup _ _ _ _ _ _ _ _ Hd).
    have Hframe := track_frame (items x) _ _ _ _ Hf. rewrite right_id in Hframe.
    apply (track_post _ _ _ _ _ Hframe). intros. multiset_solver.
  Qed.

  Lemma track_stage {A O P} (item : A -> option Id)
      (old : O -> roots) release drop x
      (all : P -> roots) finish close (join : A -> P)
      (make : effect S A Id) (setup : effect W A Id)
      (use : A -> effect S B Id) (run : A -> effect W B Id) :
    consumes old release drop -> consumes all finish close ->
    (∀ v, old x ⊎ issued_roots item (Returned v) = all (join v)) ->
    (∀ e, after (Raised e) = ∅) ->
    tracks ∅ (issued_roots item) make setup ->
    (∀ v, tracks ∅ after (use v) (run v)) ->
    tracks (old x) after
      (chain (on_error release x make) (λ v,cleanup finish (join v) (use v)))
      (chain (on_error drop x setup) (λ v,cleanup close (join v) (run v))).
  Proof.
    intros Hd Hc Hjoin Herror Hmake Huse.
    apply (track_chain _ (guarded item (old x))).
    - exact (track_guarded item _ _ _ _ _ _ Hd Hmake).
    - intros v. change (guarded _ _ _) with (old x ⊎ issued_roots item (Returned v)).
      rewrite Hjoin. exact (track_scoped _ _ _ _ _ _ Hc (Huse v)).
    - intros e. by rewrite Herror.
  Qed.
End Stages.
