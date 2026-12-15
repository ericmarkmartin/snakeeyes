From Stdlib Require Import ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Objects Methods VectorArguments VectorCall.

Definition method_input {Id} (x : Id) (a : vector_args Id) :=
  VectorArgs (x :: vector_positional a) (vector_keywords a).

Definition forwarded_args {Id} (x : Id) (a : vector_args Id) found :=
  method_vector (selected_target x found) a.

Lemma forwarded_shape {Id} (x : Id) a found :
  forwarded_args x a found = if found.2 then method_input x a else a.
Proof. destruct found as [f []], a; done. Qed.

Lemma input_members {Id} (x : Id) names a :
  vector_members names (method_input x a) = x :: vector_members names a.
Proof. done. Qed.

Section Reentry.
  Context `{Countable Id} {W Key Slot E : Type}.
  Variable m : vector_model W Id Key Slot E.
  Local Notation valid w := (valid_vector (name_key m w) (heap_of m w)).

  (* A getter can replace the class, discard the old descriptor, or
     change the argument objects. Reusing names needs only the tuple's
     elements and the strings' meanings, separate from value liveness. *)
  Definition keyword_stability names a w mid :=
    names_tuple (heap_of m mid) names a ∧
      (name_key m mid <$> vector_keys a) = (name_key m w <$> vector_keys a).

  Definition lookup_preserves_names names :=
    ∀ name x a w found mid,
      ready m MethodEntry w name names (method_input x a) ->
      lookup_method m x name w (Returned found) mid ->
      keyword_stability names a w mid.

  Lemma positional_stability : lookup_preserves_names None.
  Proof.
    intros name x a w found mid [Hvalid _] Hlookup.
    apply valid_without_names in Hvalid as [Hempty _].
    change (vector_keywords a = []) in Hempty. by rewrite /keyword_stability /names_tuple
      /vector_keys Hempty.
  Qed.

  Lemma unchanged_stability names :
    (∀ name x w found mid, lookup_method m x name w (Returned found) mid -> mid = w) ->
    lookup_preserves_names names.
  Proof.
    intros Hpure name x a w found mid [[_ [Hnames _]] _] Hlookup.
    rewrite (Hpure _ _ _ _ _ Hlookup). split; last done.
    by destruct names.
  Qed.

  Lemma valid_forwarded names x a found w mid :
    valid w names (method_input x a) ->
    keyword_stability names a w mid ->
    Forall (live (heap_of m mid)) (vector_members names (method_input x a)) ->
    valid mid names (forwarded_args x a found).
  Proof.
    intros (_ & _ & Hkeys & Hunique) [Hnames Heq] Hlive.
    rewrite /vector_members Forall_app in Hlive. destruct Hlive as [Hvalues _].
    change (Forall (live (heap_of m mid)) (x :: vector_values a)) in Hvalues.
    rewrite forwarded_shape. destruct found as [f []].
    - split; first exact Hvalues. split; first by destruct names.
      change ((None ∉ (name_key m mid <$> vector_keys a)) ∧ NoDup (name_key m mid <$> vector_keys a)).
      by rewrite Heq.
    - split; first by apply Forall_cons in Hvalues as [_ ?].
      split; first done. by rewrite Heq.
  Qed.

  Lemma method_can_forward names name x a found w mid :
    lookup_preserves_names names ->
    ready m MethodEntry w name names (method_input x a) ->
    lookup_method m x name w (Returned found) mid ->
    Forall (live (heap_of m mid)) (vector_members names (method_input x a)) ->
    ready m FunctionEntry mid found.1 names (forwarded_args x a found).
  Proof.
    intros Hstable Hready Hlookup Hlive. split; last done.
    exact (valid_forwarded _ _ _ _ _ _ (proj1 Hready) (Hstable _ _ _ _ _ _ Hready Hlookup) Hlive).
  Qed.
End Reentry.
