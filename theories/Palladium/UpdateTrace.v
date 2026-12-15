From Stdlib Require Import ssreflect.
From stdpp Require Import tactics.
From SnakeEyes.Runtime Require Import Result Effects.

(* Read an item, run an update that may use the temporary reference,
   and return the item. The costs count Palladium steps. The result
   and world relation below can be shared by other callers. *)
Section Trace.
  Context {W Id E : Type}.
  Variable read : effect W Id E.
  Variable update : Id -> effect W unit E.

  Definition update_result :=
    chain read (λ y, chain (update y) (λ _, succeed y)).

  Inductive update_trace (w : W) : nat -> api_result Id E -> W -> Prop :=
  | ReadFailed e after :
      read w (Raised e) after ->
      update_trace w 1 (Raised e) after
  | UpdateFailed y mid e after :
      read w (Returned y) mid ->
      update y mid (Raised e) after ->
      update_trace w 2 (Raised e) after
  | UpdateReturned y mid after :
      read w (Returned y) mid ->
      update y mid (Returned tt) after ->
      update_trace w 4 (Returned y) after.

  Lemma update_erase w out after :
    update_result w out after <-> ∃ steps, update_trace w steps out after.
  Proof.
    split.
    - intros ([y|e] & mid & Hget & Hnext); last first.
      { destruct Hnext as [-> ->]. exists 1. by constructor. }
      destruct Hnext as ([[]|e] & last & Haction & [-> ->]).
      + exists 4. by econstructor.
      + exists 2. by econstructor.
    - intros (steps & Hrun). inversion Hrun; subst.
      + eexists (Raised _), _. by split; [eassumption|].
      + eexists (Returned _), _. split; first eassumption.
        eexists (Raised _), _. by split; [eassumption|].
      + eexists (Returned _), _. split; first eassumption.
        eexists (Returned tt), _. by split; [eassumption|].
  Qed.

End Trace.

(* Only the intermediate worlds reached after successful reads
   must agree on the update. *)
Lemma update_trace_incl {W Id E} (read get : effect W Id E)
    (update put : Id -> effect W unit E) w :
  (∀ out after, read w out after -> get w out after) ->
  (∀ y mid, read w (Returned y) mid ->
    ∀ out after, update y mid out after -> put y mid out after) ->
  ∀ count out after, update_trace read update w count out after ->
    update_trace get put w count out after.
Proof.
  intros Hread Hnext count out after Hrun. inversion Hrun; subst; econstructor; eauto.
Qed.
