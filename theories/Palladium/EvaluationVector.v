From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects FrameScopes Evaluation VectorArguments.
From SnakeEyes.Palladium Require Import EvaluationLease.

Definition vector_token (Id : Type) := option (Id * nat).

Section Vector.
  Context {W A Id : Type}.
  Variable m : evaluator W A Id Id.
  Local Notation drop := (FrameScopes.release (frames m)).
  Variable args : vector_args Id.
  Variable names : Id.
  Local Notation n := (length (vector_values args)).
  Local Notation pack := (populate m names (vector_keys args) (vector_values args)).

  (* Allocation failure releases the existing name tuple. No vector
     storage was handed out, so there is nothing to free in that case. *)
  Definition vector_setup {T} (start : effect W (option T) Id) : effect W (option T) Id :=
    λ w out u, ∃ ok allocated, reserve_vector m n w ok allocated ∧
      if ok then ∃ t, pack allocated t ∧ start t out u
      else cleanup drop names (succeed None) allocated out u.

  (* Once the vector exists, its storage remains live throughout
     release of the names. Release can update the public world. *)
  Definition release_vector (token : vector_token Id) (err : option Id) w u :=
    match token with
    | None => u = w
    | Some (obj,count) => ∃ t, drop obj err w t ∧ free_vector m count t u
    end.

  Lemma execute_vector action w out u :
    with_vector m args names action w out u <->
      vector_setup (cleanup release_vector (Some (names,n)) (present action)) w out u.
  Proof.
    split; intros (ok & allocated & Hreserve & Hrun);
      exists ok,allocated; split; [done| |done|].
    all: destruct ok; last done.
    - destruct Hrun as (ready & released & Hpack & (t & H & Hdrop) & Hfree).
      exists ready. split; first done. exists t. split; first done. by exists released.
    - destruct Hrun as (ready & Hpack & t & H & released & Hdrop & Hfree).
      exists ready,released. split; first done. split; last done. by exists t.
  Qed.

  Lemma setup_then {T U} (setup : effect W (option T) Id)
      (run : T -> effect W (option U) Id) w out u :
    vector_setup (with_present setup run) w out u <->
    with_present (vector_setup setup) run w out u.
  Proof.
    split.
    - intros ([|] & allocated & Hreserve & Hrun).
      + destruct Hrun as (ready & Hpack & r & mid & Hinit & Hnext).
        exists r,mid. split; last done. exists true,allocated. split; first done. by exists ready.
      + destruct Hrun as (ready & [-> ->] & Hdrop).
        exists (Returned None),u. split; last done.
        exists false,allocated. split; first done. by exists allocated.
    - intros (r & mid & ([|] & allocated & Hreserve & Hinit) & Hnext).
      + destruct Hinit as (ready & Hpack & Hinit).
        exists true,allocated. split; first done.
        exists ready. split; first done. by exists r,mid.
      + destruct Hinit as (ready & [-> ->] & Hdrop). destruct Hnext as [-> ->].
        exists false,allocated. split; first done. by exists allocated.
  Qed.

  Lemma vector_setup_equiv {T} (left right : effect W (option T) Id) :
    (∀ w out u, left w out u <-> right w out u) ->
    ∀ w out u, vector_setup left w out u <-> vector_setup right w out u.
  Proof.
    intros Heq w out u. split; intros ([|] & allocated & Hreserve & Hrun).
    all: try (exists false,allocated; done).
    all: destruct Hrun as (ready & Hpack & Hstart);
      exists true,allocated.
    all: split; first done.
    all: exists ready; split; first done.
    all: by apply Heq.
  Qed.
End Vector.
