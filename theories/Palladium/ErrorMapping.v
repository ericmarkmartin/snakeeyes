From Stdlib Require Import ssreflect.
From stdpp Require Import tactics.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Palladium Require Import UpdateTrace.

(* A foreign binding can store exception handles in a different type
   from object identities. Interpret them in the world where the
   operation finishes, after any rollback and cleanup. *)
Section ExceptionMap.
  Context {W Id E : Type}.
  Variable identify : W -> E -> Id.

  Definition identify_result {A} (after : W) (out : api_result A E) : api_result A Id :=
    match out with Returned x => Returned x | Raised e => Raised (identify after e) end.

  Definition identify_effect {A} (op : effect W A E) : effect W A Id :=
    λ w out after, match out with
    | Returned x => op w (Returned x) after
    | Raised x => ∃ e, x = identify after e ∧ op w (Raised e) after
    end.

  Lemma identify_trace (read : effect W Id E) (update : Id -> effect W unit E)
      w count out after :
    update_trace (identify_effect read) (λ y, identify_effect (update y)) w count out after <->
    ∃ original, out = identify_result after original ∧ update_trace read update w count original after.
  Proof.
    split.
    - inversion 1 as [x last Hread|y mid x last Hread Hupdate|y mid last Hread Hupdate]; subst.
      + destruct Hread as (e & -> & Hread). exists (Raised e). by split; last constructor.
      + destruct Hupdate as (e & -> & Hupdate). exists (Raised e). split; first done.
        by eapply UpdateFailed with y mid.
      + exists (Returned y). split; first done. by eapply UpdateReturned with mid.
    - intros (original & -> & Hrun).
      inversion Hrun as [e last Hread|y mid e last Hread Hupdate|y mid last Hread Hupdate]; subst.
      + constructor. by exists e.
      + eapply UpdateFailed with y mid; first done. by exists e.
      + by eapply UpdateReturned with mid.
  Qed.

  Lemma identify_result_inj after {A} (a b : api_result A E) :
    (∀ e e', identify after e = identify after e' -> e = e') ->
    identify_result after a = identify_result after b -> a = b.
  Proof. destruct a, b; simpl; naive_solver. Qed.
End ExceptionMap.
