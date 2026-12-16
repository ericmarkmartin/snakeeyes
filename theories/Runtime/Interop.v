From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Calls.

(* A destination identifies the implementation selected for this call.
   Identifying code does not identify the callable object. In particular,
   two functions can share code and have different closures or receivers. *)
Inductive destination (Frame Native : Type) :=
| PythonFrame (body : Frame)
| NativeEntry (entry : Native)
| OtherEntry.
Arguments PythonFrame {Frame Native} _.
Arguments NativeEntry {Frame Native} _.
Arguments OtherEntry {Frame Native}.

Definition positional (W Id E : Type) := Id -> list Id -> effect W Id E.

Record call_semantics (W Id E Frame Native : Type) := CallSemantics {
  (* Selection takes place in the world after evaluation of all operands.
     The fallback can handle user-defined callables and arity errors. *)
  resolve : Id -> list Id -> W -> destination Frame Native;
  enter : destination Frame Native -> positional W Id E
}.
Arguments CallSemantics {W Id E Frame Native} _ _.
Arguments resolve {W Id E Frame Native} _.
Arguments enter {W Id E Frame Native} _.

Section Calls.
  Context {W Id E Frame Native : Type}.
  Variable m : call_semantics W Id E Frame Native.
  Implicit Types (k : destination Frame Native) (f x : Id) (xs : list Id)
    (w after : W) (out : api_result Id E).

  Definition call : positional W Id E := λ f xs w,
    enter m (resolve m f xs w) f xs w.

  Lemma call_selected f xs w k :
    resolve m f xs w = k -> call f xs w = enter m k f xs w.
  Proof. by rewrite /call; intros ->. Qed.

  (* This evidence is about a resolved implementation and the actual
     argument list. It cannot be inferred just from a source name. *)
  Definition unary_entry k (action : Id -> effect W Id E) :=
    forall f xs w, resolve m f xs w = k ->
      exists x, xs = [x] /\ forall out after,
        enter m k f [x] w out after <-> action x w out after.

  Lemma call_unary k action f x w out after :
    unary_entry k action -> resolve m f [x] w = k ->
    call f [x] w out after <-> action x w out after.
  Proof.
    intros Hentry Hk. rewrite (call_selected _ _ _ _ Hk).
    destruct (Hentry _ _ _ Hk) as (y & [= <-] & Hbody). apply Hbody.
  Qed.

  Definition relay (x : Id) := call x [].

  Lemma nested k f x w out after :
    unary_entry k relay -> resolve m f [x] w = k ->
    call f [x] w out after <-> call x [] w out after.
  Proof. apply call_unary. Qed.

  Lemma nested_frame k f x w body out after :
    unary_entry k relay -> resolve m f [x] w = k ->
    resolve m x [] w = PythonFrame body ->
    call f [x] w out after <-> enter m (PythonFrame body) x [] w out after.
  Proof.
    intros Hentry Hk Hframe. rewrite (nested k _ _ _ _ _ Hentry Hk).
    by rewrite (call_selected _ _ _ _ Hframe).
  Qed.

  (* Correspondence to the no-argument public API is a separate fact.
     An implementation with extra failure paths must include them in
     the selected call semantics before using this equivalence. *)
  Definition noargs_agree (public : call_model W Id E) :=
    forall x w out after, apply_call public x None None w out after <->
      call x [] w out after.
End Calls.
