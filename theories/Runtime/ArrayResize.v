From Stdlib Require Import PeanoNat Lia List ZArith ssreflect.
From SnakeEyes.Runtime Require Import Indexed Length.
From stdpp Require Import base.
From SnakeEyes.Runtime Require Import Result Effects EffectProgram ArrayCapacity ArrayDrain ArrayProgram.
Import ListNotations.
Local Open Scope nat_scope.

(* Slots past the initialized prefix are private. A successful resize
   may change identity. A rejected request tells its caller whether it
   still owns the old cursor or whether the service already consumed it. *)
Record cursor (O : Type) := Cursor {
  target : O;
  capacity : nat;
  items : list O
}.
Arguments Cursor {O} _ _ _.
Arguments target {O} _.
Arguments capacity {O} _.
Arguments items {O} _.

Definition used {O} (c : cursor O) := length (items c).
Definition valid {O} (c : cursor O) := used c <= capacity c.
Inductive phase := Grow | Trim.
Inductive decision (O E : Type) :=
  | Moved (destination : O)
  | Rejected (error : E)
  | Consumed (error : E).
Arguments Moved {O E} _.
Arguments Rejected {O E} _.
Arguments Consumed {O E} _.

Record service (W O A E : Type) := Service {
  create : nat -> program W O E;
  resize : phase -> cursor O -> nat -> W -> decision O E * W;
  write : cursor O -> O -> W -> W;
  deliver : cursor O -> W -> A * W;
  cancel : cursor O -> E -> W -> W;
  release : O -> E -> W -> W
}.
Arguments Service {W O A E} _ _ _ _ _ _.
Arguments create {W O A E} _.
Arguments resize {W O A E} _.
Arguments write {W O A E} _.
Arguments deliver {W O A E} _.
Arguments cancel {W O A E} _.
Arguments release {W O A E} _.

Section Resize.
  Context {W O A E : Type} {maximum : Z}.
  Variable kind : array_kind.
  Variable p : service W O A E.
  Local Notation state := (cursor O).
  Local Notation size := (length_value maximum).
  Local Notation count n := (Z.to_nat (length_Z n)).
  Implicit Types (c d : state) (w mid after : W) (v : O) (n : size).

  Definition reserve n : program W state E :=
    let request := initial kind (count n) in
    bind (create p request) (λ dst, ret (Cursor dst request [])).

  Definition request stage c :=
    match stage with
    | Grow => before_store kind (capacity c) (used c)
    | Trim => before_finish kind (capacity c) (used c)
    end.

  Definition relinquish item e w :=
    match item with Some x => release p x e w | None => w end.

  (* A pending item has not yet entered the initialized prefix.
     A failed growth releases that occurrence exactly once. *)
  Definition prepare stage c item : program W state E := λ w,
    match request stage c with
    | None => (Returned c,w)
    | Some amount =>
        match resize p stage c amount w with
        | (Moved dst,mid) => (Returned (Cursor dst amount (items c)),mid)
        | (Rejected e,mid) => (Raised e,cancel p c e (relinquish item e mid))
        | (Consumed e,mid) => (Raised e,relinquish item e mid)
        end
    end.

  Definition install v c : program W state E := λ w,
    (Returned (Cursor (target c) (capacity c) (items c ++ [v])),write p c v w).
  Definition append c v := bind (prepare Grow c (Some v)) (install v).

  Definition publish c : program W A E := λ w,
    (Returned (deliver p c w).1,(deliver p c w).2).
  Definition finish c := bind (prepare Trim c None) publish.

  Context {M : Type}.
  Variable read : O -> M -> program W (option O) E.
  Definition worker :=
    ArrayProgram reserve read append finish (cancel p).

  Lemma reserve_ok n w c after :
    reserve n w = (Returned c,after) ->
    items c = [] /\ capacity c = initial kind (count n) /\ valid c.
  Proof.
    rewrite /reserve /bind.
    destruct (create p _ w) as [[dst|e] last]; last discriminate.
    intros [= <- <-]. repeat split. by apply Nat.le_0_l.
  Qed.

  Lemma prepared stage c item w d after :
    prepare stage c item w = (Returned d,after) ->
    capacity d = chosen (capacity c) (request stage c) /\ items d = items c.
  Proof.
    rewrite /prepare. destruct (request stage c) as [n|].
    - destruct (resize p stage c n w) as [[dst|e|e] mid]; try discriminate.
      by intros [= <- <-].
    - by intros [= <- <-].
  Qed.

  Lemma rejected stage c item w amount e mid :
    request stage c = Some amount -> resize p stage c amount w = (Rejected e,mid) ->
    prepare stage c item w = (Raised e,cancel p c e (relinquish item e mid)).
  Proof. intros Hreq Hdecision. by rewrite /prepare Hreq Hdecision. Qed.

  Lemma consumed stage c item w amount e mid :
    request stage c = Some amount -> resize p stage c amount w = (Consumed e,mid) ->
    prepare stage c item w = (Raised e,relinquish item e mid).
  Proof. intros Hreq Hdecision. by rewrite /prepare Hreq Hdecision. Qed.

  Lemma append_ok c v w d after :
    append c v w = (Returned d,after) ->
    items d = items c ++ [v] /\
    capacity d = chosen (capacity c) (request Grow c) /\
    (valid c -> valid d).
  Proof.
    rewrite /append /bind.
    destruct (prepare Grow c (Some v) w) as [[ready|e] mid] eqn:Hready; last discriminate.
    have [Hcap Hitems] := prepared _ _ _ _ _ _ Hready.
    intros [= <- <-]. split; first by rewrite /= Hitems.
    split; first done. intros Hvalid. rewrite /valid /used /= length_app Hitems Hcap /=.
    rewrite Nat.add_1_r. by apply store_fits.
  Qed.

  Lemma finish_ok c w (v : A) after :
    finish c w = (Returned v,after) ->
    exists d mid, items d = items c /\ capacity d = chosen (capacity c) (request Trim c) /\
      deliver p d mid = (v,after) /\ (valid c -> valid d).
  Proof.
    rewrite /finish /bind.
    destruct (prepare Trim c None w) as [[ready|e] mid] eqn:Hready; last discriminate.
    have [Hcap Hitems] := prepared _ _ _ _ _ _ Hready.
    rewrite /publish. destruct (deliver p ready mid) as [answer last] eqn:Hanswer.
    intros [= <- <-]. exists ready,mid. split; first done. split; first done. split; first done.
    intros Hvalid. rewrite /valid /used Hitems Hcap. by apply finish_fits.
  Qed.
End Resize.
