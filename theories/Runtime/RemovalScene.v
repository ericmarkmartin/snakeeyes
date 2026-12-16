From Stdlib Require Import ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects CacheScene CacheProgram RemovalProgram.

Inductive mode := Removed | Absent | Finalizer | HashFailure | MappingMiss | MappingFailure.
Inductive event :=
  | Delete (exact : bool) (table key : nat)
  | Retire (previous : option nat)
  | Dismiss (other : nat)
  | Chain (saved current : nat).

Record state := State {
  installed : option nat;
  context : option (nat * nat);
  history : list event
}.

Definition start k :=
  match k with
  | Absent | MappingMiss => State None None []
  | _ => State (Some original) None []
  end.
Definition emit s e := State (installed s) (context s) (history s ++ [e]).
Definition direct k := match k with MappingMiss | MappingFailure => false | _ => true end.

Definition remove k b (a : nat * nat) s :=
  let u := emit s (Delete b a.1 a.2) in
  match k with
  | MappingMiss | HashFailure => (Raised key_error,u)
  | MappingFailure => (Raised flag_error,u)
  | Finalizer =>
      let gone := State None (context u) (history u) in
      let t := emit gone (Retire (installed gone)) in
      (Returned tt,State (Some replacement) (context t) (history t))
  | _ => (Returned tt,State None (context u) (history u))
  end.

Definition combine old other s :=
  (other, State (installed s) (Some (other,old)) (history s ++ [Chain old other])).

Definition cleanup k : RemovalProgram.callbacks state nat := {|
  unlink := remove k;
  is_missing := Nat.eqb key_error;
  dismiss := λ e s,emit s (Dismiss e);
  chain_error := combine
|}.

Definition cache k : CacheProgram.program state nat := {|
  mapping := λ _,primary;
  exact := λ _ _,direct k;
  null_object := none_value;
  spec_name := spec_key;
  flag_name := flag_key;
  query := λ _ _ s,(Returned (installed s),s);
  attribute := λ _ _ s,(Returned None,s);
  evaluate := λ _ s,(Returned false,s);
  invoke := λ _ s,(Returned none_value,s);
  dispose := λ _ _ s,s;
  prune := λ _ s,s
|}.

Definition outcome k :=
  match k with HashFailure => key_error | MappingFailure => flag_error | _ => init_error end.
Definition inner k :=
  match k with HashFailure => Raised key_error | MappingFailure => Raised flag_error
  | _ => Returned tt end.
Definition attempt k := Delete (direct k) primary name.
Definition observed k :=
  match k with
  | Finalizer => State (Some replacement) None [attempt k;Retire None]
  | HashFailure | MappingFailure => State (Some original) None [attempt k]
  | MappingMiss => State None None [attempt k;Dismiss key_error]
  | _ => State None None [attempt k]
  end.
Definition final k :=
  match k with
  | HashFailure | MappingFailure => State (Some original) (Some (outcome k,init_error))
      [attempt k;Chain init_error (outcome k)]
  | _ => observed k
  end.

Theorem during k : run_delete (cache k) (cleanup k) name (start k) = (inner k,observed k).
Proof. destruct k; by vm_compute. Qed.

Theorem recorded k :
  recover (cache k) (cleanup k) name init_error (start k) = (outcome k,final k).
Proof. destruct k; by vm_compute. Qed.

Corollary key_error_paths :
  context (final HashFailure) = Some (key_error,init_error) ∧
  outcome HashFailure = key_error ∧ outcome MappingMiss = init_error ∧
  history (final MappingMiss) = [Delete false primary name;Dismiss key_error].
Proof. done. Qed.

Corollary reentered :
  installed (final Finalizer) = Some replacement ∧
  history (final Finalizer) = [Delete true primary name;Retire None] ∧
  outcome Finalizer = init_error.
Proof. done. Qed.
