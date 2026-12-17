From Stdlib Require Import List ssreflect.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup FilteredLookup.
Import ListNotations.

(* Positional getattr with all argument identities already evaluated.
   The underlying lookup must implement string validation as well as
   descriptor dispatch. A direct optional route may report absence
   without ever installing an exception. *)
Section Getattr.
  Context {W O E : Type}.
  Variable model : lookup_model W O E.

  Definition with_default (x name fallback : O) : effect W O E :=
    chain (optional_lookup model Attribute x name)
      (fun hit => succeed (match hit with Some y => y | None => fallback end)).

  Definition builtin_getattr (arity_error : list O -> W -> E -> W -> Prop)
      (args : list O) : effect W O E :=
    match args with
    | [x;name] => get model Attribute x name
    | [x;name;fallback] => with_default x name fallback
    | _ => reject (arity_error args)
    end.

  Lemma getattr_arity arity_error args w out after :
    length args <> 2 -> length args <> 3 ->
    builtin_getattr arity_error args w out after <->
    exists e, out = Raised e /\ arity_error args w e after.
  Proof. destruct args as [|x [|n [|d [|t rest]]]]; simpl; intuition. Qed.

  Lemma default_return x name fallback w y after :
    with_default x name fallback w (Returned y) after <->
    optional_lookup model Attribute x name w (Returned (Some y)) after \/
    (optional_lookup model Attribute x name w (Returned None) after /\ y = fallback).
  Proof.
    unfold with_default. rewrite chain_returned. split.
    - intros ([v|] & mid & Hlookup & [= ->] & ->); auto.
    - intros [H|[H ->]]; [exists (Some y),after|exists None,after]; by split.
  Qed.

  Lemma default_raise x name fallback w e after :
    with_default x name fallback w (Raised e) after <->
    optional_lookup model Attribute x name w (Raised e) after.
  Proof.
    unfold with_default. rewrite chain_raised. split; last by left.
    by intros [H|(v & mid & _ & [=] & _)].
  Qed.

  (* A getter may mutate before raising AttributeError. Clearing that
     exception may run more cleanup. Return the already evaluated
     fallback in the world left by both operations. *)
  Lemma missing_default x name fallback w e mid after :
    direct_lookup model Attribute w x = None ->
    effect_at (get model Attribute x name) w (Raised e) mid ->
    is_missing model Attribute e = true ->
    (forall t, clear_missing model e mid t <-> t = after) ->
    effect_at (with_default x name fallback) w (Returned fallback) after.
  Proof.
    intros Hroute Hread Hmiss Hclear. eapply chain_success_at.
    - exact (optional_slot_missing model Attribute x name w e mid after
        Hroute Hread Hmiss Hclear).
    - by intros.
  Qed.
End Getattr.
