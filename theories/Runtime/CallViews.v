From Stdlib Require Import ssreflect.
From stdpp Require Import list gmap.
From SnakeEyes.Runtime Require Import Result Effects Calls Interop
  Methods VectorArguments VectorCall.

(* Give the packed, method and vector APIs a common positional
   interpretation. A supplied model still handles packed arguments,
   keyword calls, lookup and type operations. A null argument tuple
   and null keyword dictionary identify the no-argument entry. *)
Section Views.
  Context {W Id E Frame Native : Type}.
  Variable m : call_semantics W Id E Frame Native.
  Variable public : call_model W Id E.

  Definition noargs_view : call_model W Id E := {|
    tuple_args := tuple_args public;
    dict_args := dict_args public;
    dispatch := dispatch public;
    invoke := λ route f args kwargs,
      match args, kwargs with
      | None, None => call m f []
      | _, _ => invoke public route f args kwargs
      end;
    actual_type := actual_type public;
    is_type := is_type public;
    flags := flags public;
    subtype := subtype public;
    test_type := test_type public;
    type_field_value := type_field_value public;
    is_text := is_text public
  |}.

  Lemma packed_unchanged f args kwargs w r u :
    (args ≠ None ∨ kwargs ≠ None) ->
    (apply_call noargs_view f args kwargs w r u <-> apply_call public f args kwargs w r u).
  Proof. destruct args, kwargs; naive_solver. Qed.

  Lemma noargs_sound f w r u :
    apply_call noargs_view f None None w r u -> call m f [] w r u.
  Proof. by intros []. Qed.

  (* Agreement in both directions requires the route to accept all
     successful calls. Exception paths need no extra hypothesis. *)
  Lemma noargs_exact :
    noargs_agree m noargs_view <->
    ∀ f w x after, call m f [] w (Returned x) after -> dispatch public w f ≠ NotCallable.
  Proof.
    split.
    - intros H f w x after Hrun. by apply H in Hrun as [_ Hroute].
    - intros H f w r after. split; first apply noargs_sound.
      intros Hrun. split; first done. destruct r as [x|e]; last done. by eapply H.
  Qed.
End Views.

Section Vector.
  Context {W Key S E Frame Native : Type} `{Countable Id}.
  Variable m : call_semantics W Id E Frame Native.
  Variable base : vector_model W Id Key S E.
  Local Notation public := (calls base).
  Local Notation previous := (methods base).

  Definition positional_methods : method_model W Id S E := {|
    method_attrs := method_attrs previous;
    direct_plan := direct_plan previous;
    call_function := call m;
    drop_target := drop_target previous
  |}.

  Definition positional_vectors : vector_model W Id Key S E := {|
    calls := noargs_view m public;
    methods := positional_methods;
    name_key := name_key base;
    lookup_method := lookup_method base;
    keyword_call := keyword_call base
  |}.

  Lemma vector_noargs f w r after :
    direct positional_vectors f (VectorArgs [] []) w r after <->
    apply_call (calls positional_vectors) f None None w r after.
  Proof. done. Qed.

  Lemma vector_calls f xs w r after :
    direct positional_vectors f (VectorArgs xs []) w r after ->
    call m f xs w r after.
  Proof. by intros []. Qed.

  Lemma vector_callable f xs w r after :
    dispatch public w f ≠ NotCallable ->
    (direct positional_vectors f (VectorArgs xs []) w r after <-> call m f xs w r after).
  Proof.
    intros Hroute. split; first apply vector_calls. intros Hcall.
    split; first done. by destruct r.
  Qed.

  Lemma vector_keywords_unchanged f xs kv more w r after :
    direct positional_vectors f (VectorArgs xs (kv :: more)) w r after <->
    direct base f (VectorArgs xs (kv :: more)) w r after.
  Proof. done. Qed.
End Vector.
