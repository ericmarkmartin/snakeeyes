From Stdlib Require Import List Lia ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace Indexed ParseArgs
  TupleView ArgumentSlots GraphArguments ArgumentChoice RequiredObject FirstSlot.

Definition two_optional := Pattern 0 2 0.

Lemma valid_optional {Id : Type} (t : Id) bytes :
  matches two_optional bytes -> valid TupleInput two_optional bytes (Some t).
Proof.
  intros Hm. split; first done. split; first done.
  split; first by change (2 <= 8)%nat; lia. intros _. by exists t.
Qed.

Lemma self_prepared `{Countable Id} {V : Type} (encode : Id -> V) p h t :
  live h t -> prepared encode p h t (encode t) t.
Proof. by intros Hlive _. Qed.

(* Widening |O to |OO changes the returned result precisely on pairs.
   In particular the old empty-tuple fallback and both diagnostics
   outside the accepted arity range are preserved. *)
Section Widen.
  Context `{Countable Id}.
  Variable system typ : Id.
  Local Notation model := (arguments system typ).
  Implicit Types (h : object_heap Id) (t : Id).

  Definition reply h t :=
    match read_tuple h t with
    | Some [x;y] => Returned x
    | _ => answer system typ true t h
    end.

  Lemma reply_chosen h t :
    chosen system typ two_optional h t t = reply h t.
  Proof.
    rewrite /chosen /receipt /unpack /reply /answer /decision.
    change (contents _ _ h t) with (read_tuple h t).
    by destruct (read_tuple h t) as [[|x [|y [|z xs]]]|].
  Qed.

  Lemma reply_exact h t :
    effect_at (choose_slot model two_optional t t) h (reply h t) h.
  Proof. rewrite -reply_chosen. apply chosen_exact. Qed.

  Theorem agreement_iff h t :
    reply h t = answer system typ true t h <->
      ¬ ∃ x y, read_tuple h t = Some [x;y].
  Proof.
    rewrite /reply /answer /decision.
    destruct (read_tuple h t) as [[|x [|y [|z xs]]]|];
      try by split; [intros _ (a & b & Hbad)|].
    split; first done. intros Hbad. exfalso. apply Hbad. by exists x,y.
  Qed.

  Lemma two_supplied h t x y :
    read_tuple h t = Some [x;y] ->
    reply h t = Returned x ∧ answer system typ true t h = Raised typ.
  Proof. intros Hrow. by rewrite /reply /answer /decision Hrow. Qed.

  Context {V : Type}.
  Variable encode : Id -> V.

  (* After a failed parse the first word still holds the earlier
     initialization. Neither word gives a right to access that object. *)
  Definition first_bytes h t :=
    match reply h t with Returned x => encode x | Raised _ => encode t end.

  Definition second_bytes h t (old : V) :=
    match read_tuple h t with Some [_;y] => encode y | _ => old end.

  Lemma patched h t old :
    patch encode [encode t;old] (writes (receipt system typ two_optional h t)) =
      [first_bytes h t;second_bytes h t old].
  Proof.
    rewrite /first_bytes /second_bytes /receipt /unpack /reply /answer /decision.
    change (contents _ _ h t) with (read_tuple h t).
    by destruct (read_tuple h t) as [[|x [|y [|z xs]]]|].
  Qed.

  Lemma error_bytes h t old e :
    reply h t = Raised e ->
    first_bytes h t = encode t ∧ second_bytes h t old = old.
  Proof.
    intros He. rewrite /first_bytes He. split; first done.
    unfold reply in He. unfold second_bytes.
    by destruct (read_tuple h t) as [[|x [|y [|z xs]]]|].
  Qed.
End Widen.
