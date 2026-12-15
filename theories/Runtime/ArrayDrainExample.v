From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Indexed Length.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram ArrayCapacity ArrayDrain ArrayProgram.
Import ListNotations.
Local Open Scope nat_scope.
From SnakeEyes.Runtime Require Import LengthHint Collections SequenceIterator ArrayTrace ArrayWorker ArrayResize.
From SnakeEyes.Runtime Require Import HintProgram HintExample ArrayShape.

(* A deterministic service profile with a finite input. Two failures
   can return the same exception yet leave different obligations for
   the caller. Event lists in the world have newest entries first. *)
Inductive failure := Available | EndError | Refuse (stage : phase) | Retire (stage : phase).
Inductive event :=
| Start (kind : array_kind) (amount : nat)
| Yield (x : obj)
| Exhaust | ReadError
| Resize (stage : phase) (amount : nat)
| Stored (x : obj)
| Finished (dst : obj) (slots : nat)
| Disposed (dst error : obj)
| Dropped (x error : obj)
| Kept (xs : list obj).
Record world := World {
  input : list obj;
  output : option (obj * list obj);
  retained : list obj;
  events : list event
}.

Definition start xs := World xs None [] [].
Definition log e w := World (input w) (output w) (retained w) (e :: events w).
Definition put dst xs e w := World (input w) (Some (dst,xs)) (retained w) (e :: events w).
Definition saved xs w :=
  World (input w) (output w) (xs ++ retained w) (Kept xs :: events w).

(* Installed slots, unreturned slots and privately owned slots each
   contribute one root per occurrence in the Iris interpretation. *)
Definition kept w :=
  match output w with
  | None => retained w
  | Some (_,xs) => xs ++ retained w
  end.

Definition private kind (c : cursor obj) :=
  match kind with ListPayload => items c | TuplePayload => target c :: items c end.

Definition read f (_ : obj) (_ : unit) : program world (option obj) obj := λ w,
  match input w with
  | x :: xs => (Returned (Some x), World xs (output w) (retained w) (Yield x :: events w))
  | [] => match f with
    | EndError => (Raised Other,log ReadError w)
    | _ => (Returned None,log Exhaust w)
    end
  end.

Definition same_stage a b :=
  match a,b with Grow,Grow | Trim,Trim => true | _,_ => false end.

Definition resize kind f stage c amount w : decision obj obj * world :=
  let reached := log (Resize stage amount) w in
  let dst := match kind,stage with TuplePayload,Grow => Value | _,_ => target c end in
  match f with
  | Refuse at_step => if same_stage stage at_step then (Rejected Overflow,reached)
      else (Moved dst,reached)
  | Retire at_step => if same_stage stage at_step
      then (Consumed Overflow,saved (items c) reached) else (Moved dst,reached)
  | _ => (Moved dst,reached)
  end.

Definition cancel kind c e w :=
  match kind with
  | TuplePayload => log (Disposed (target c) e) w
  | ListPayload => put (target c) (items c) (Kept (items c)) w
  end.

Definition allocator {A} kind f dst (deliver_to : cursor obj -> obj)
    (reply : cursor obj -> A) : service world obj A obj :=
  Service (λ amount w, (Returned dst,log (Start kind amount) w))
    (resize kind f) (λ _ x, log (Stored x))
    (λ c w, (reply c,put (deliver_to c) (items c)
      (Finished (deliver_to c) (capacity c)) w))
    (cancel kind) (λ x e, log (Dropped x e)).

Definition list_service f dst := allocator ListPayload f dst (λ _, dst) (λ _, tt).
Definition tuple_service f := allocator TuplePayload f Target target target.
Definition list_program f dst :=
  worker (maximum:=maximum) ListPayload (list_service f dst) (read f).
Definition tuple_program f :=
  worker (maximum:=maximum) TuplePayload (tuple_service f) (read f).

Local Notation len := (length_value maximum).
Definition zero : len := @make_length maximum 0 ltac:(unfold maximum; lia).
Definition one : len := @make_length maximum 1 ltac:(unfold maximum; lia).
Definition sample := [Item;Item;Iterator].
Definition listed f n xs :=
  execute (list_program f Target) Iterator tt (S (length xs)) n (start xs).
Definition packed f n xs :=
  execute (tuple_program f) Iterator tt (S (length xs)) n (start xs).

Definition packed_result := World [] (Some (Value,sample)) []
  [Finished Value 3; Resize Trim 3; Exhaust;
   Stored Iterator; Yield Iterator; Stored Item; Yield Item;
   Stored Item; Resize Grow 12; Yield Item; Start TuplePayload 0].
Definition listed_result := World [] (Some (Target,sample)) []
  [Finished Target 4; Exhaust; Stored Iterator; Yield Iterator;
   Stored Item; Yield Item; Stored Item; Resize Grow 4; Yield Item; Start ListPayload 0].

Example aliases :
  packed Available zero sample = Some (Returned Value,packed_result) /\
  listed Available zero sample = Some (Returned tt,listed_result) /\
  kept packed_result = sample /\ kept listed_result = sample.
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition pair_input := [Item;Iterator].
Definition refused := World [] None []
  [Disposed Target Overflow; Dropped Iterator Overflow; Resize Grow 13;
   Yield Iterator; Stored Item; Yield Item; Start TuplePayload 1].
Definition retired := World [] None [Item]
  [Dropped Iterator Overflow; Kept [Item]; Resize Grow 13;
   Yield Iterator; Stored Item; Yield Item; Start TuplePayload 1].

Example growing :
  packed (Refuse Grow) one pair_input = Some (Raised Overflow,refused) /\
  packed (Retire Grow) one pair_input = Some (Raised Overflow,retired) /\
  kept refused = [] /\ kept retired = [Item].
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition trimmed := World [] None [Item]
  [Kept [Item]; Resize Trim 1; Exhaust; Stored Item; Yield Item; Start TuplePayload 10].
Definition deferred := World [] (Some (Target,[Item])) []
  [Kept [Item]; Resize Trim 4; Exhaust; Stored Item; Yield Item; Start ListPayload 8].

Example shrinking :
  packed (Retire Trim) ten [Item] = Some (Raised Overflow,trimmed) /\
  listed (Refuse Trim) eight [Item] = Some (Raised Overflow,deferred).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example failed_read :
  packed EndError ten [Item] = Some (Raised Other, World [] None []
    [Disposed Target Other; ReadError; Stored Item; Yield Item; Start TuplePayload 10]) /\
  listed EndError eight [Item] = Some (Raised Other, World [] (Some (Target,[Item])) []
    [Kept [Item]; ReadError; Stored Item; Yield Item; Start ListPayload 8]).
Proof. vm_compute. repeat split; reflexivity. Qed.


(* A bound follows from the finite input, independently of its hint. *)
Section Progress.
  Context {A : Type}.
  Variable kind : array_kind.
  Variable f : failure.
  Variable dst : obj.
  Variable deliver_to : cursor obj -> obj.
  Variable reply : cursor obj -> A.
  Local Notation service := (allocator kind f dst deliver_to reply).
  Local Notation p := (worker (maximum:=maximum) kind service (read f)).
  Local Notation m := (ArrayProgram.model p).

  Lemma initial_input n w c after :
    seed m n w (Returned c) after -> input after = input w.
  Proof. by intros [_ ->]. Qed.

  Lemma same_input stage c amount w dst' after :
    resize kind f stage c amount w = (Moved dst',after) -> input after = input w.
  Proof.
    rewrite /resize. destruct f as [| |s|s]; try destruct (same_stage stage s);
      intros H; inversion H; done.
  Qed.

  Lemma appended_input c x w d after :
    store m c x w (Returned d) after -> input after = input w.
  Proof.
    intros H. apply (stored_result p) in H. change (append kind service c x w = (Returned d,after)) in H.
    rewrite /append /bind /prepare in H.
    destruct (request kind Grow c) as [amount|]; last by injection H as _ <-.
    change (ArrayResize.resize service Grow c amount w)
      with (resize kind f Grow c amount w) in H.
    destruct (resize kind f Grow c amount w) as [[dst'|e|e] mid] eqn:Hresize;
      try discriminate.
    injection H as _ <-. exact (same_input _ _ _ _ _ _ Hresize).
  Qed.

  Lemma progress it token c w d mid :
    step m it token c w (Returned (inl d)) mid ->
    length (input mid) < length (input w).
  Proof.
    intros H. apply ArrayDrain.accepted in H as (x & first & Hnext & Hstore).
    rewrite (appended_input _ _ _ _ _ Hstore).
    apply (read_result p) in Hnext.
    change (read f it token w = (Returned (Some x),first)) in Hnext. rewrite /read in Hnext.
    destruct (input w) as [|y ys]; first by destruct f; discriminate.
    injection Hnext as _ <-. simpl. lia.
  Qed.
End Progress.
