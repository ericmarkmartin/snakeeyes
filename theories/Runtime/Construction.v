From Stdlib Require Import ZArith List Lia.
From SnakeEyes.Runtime Require Import Result Indexed.
Import ListNotations.
Local Open Scope Z_scope.

(* A missing slot is a C NULL, different from a slot containing Python None. *)
Definition vacant {O} (n : Z) : list (option O) := repeat None (Z.to_nat n).

Inductive build_failure := NegativeSize | AllocationFailed | InvalidSlot | SharedTuple.

Record construction_model (W O E : Type) := {
  arrays : array_model W O E;
  allocate : array_kind -> Z -> W -> O -> W -> Prop;
  build_error : build_failure -> W -> E -> W -> Prop;
  install : array_kind -> O -> list (option O) -> W -> W -> Prop;
  tuple_shared : W -> O -> Prop
}.
Arguments arrays {W O E} _.
Arguments allocate {W O E} _.
Arguments build_error {W O E} _.
Arguments install {W O E} _.
Arguments tuple_shared {W O E} _.

Section Construction.
  Context {W O E : Type}.
  Variable model : construction_model W O E.

  Inductive create (kind : array_kind) (n : Z) (w : W) : api_result O E -> W -> Prop :=
  | Created obj after : 0 <= n -> allocate model kind n w obj after ->
      create kind n w (Returned obj) after
  | BadSize e after : n < 0 -> build_error model NegativeSize w e after ->
      create kind n w (Raised e) after
  | NoSpace e after : 0 <= n -> build_error model AllocationFailed w e after ->
      create kind n w (Raised e) after.

  (* The incoming reference is consumed even when the store is refused. *)
  Definition reject_item (why : build_failure) (item : O) w e after :=
    exists mid, release_item (arrays model) item w mid /\ build_error model why mid e after.

  Definition drop_previous (old : option O) mid after :=
    match old with None => after = mid | Some x => release_item (arrays model) x mid after end.

  (* CPython can reuse a shared empty tuple. A store may fail the ownership
     check before the index check in that case. *)
  Definition slot_error (kind : array_kind) (slots : list (option O)) why :=
    why = InvalidSlot \/ (kind = TuplePayload /\ slots = [] /\ why = SharedTuple).

  Inductive fill (kind : array_kind) (obj : O) (slots : list (option O)) (n : Z)
      (item : O) (w : W) : list (option O) -> api_result unit E -> W -> Prop :=
  | Filled old mid after : at_index slots n = Some old ->
      install model kind obj (replace_at slots n (Some item)) w mid ->
      drop_previous old mid after ->
      fill kind obj slots n item w (replace_at slots n (Some item)) (Returned tt) after
  | Refused why e after : at_index slots n = None -> slot_error kind slots why ->
      reject_item why item w e after ->
      fill kind obj slots n item w slots (Raised e) after.

  Lemma fill_vacant kind obj slots n item w updated out after :
    at_index slots n = Some None ->
    fill kind obj slots n item w updated out after ->
    out = Returned tt /\ updated = replace_at slots n (Some item) /\
    install model kind obj updated w after.
  Proof.
    intros Hslot Hfill. inversion Hfill as [old mid ? Hread Hwrite Hdrop|]; subst;
      [|congruence].
    rewrite Hslot in Hread. inversion Hread; subst. simpl in Hdrop. subst. auto.
  Qed.

  Lemma fill_singleton kind obj item w updated out after :
    fill kind obj (vacant 1) 0 item w updated out after ->
    out = Returned tt /\ updated = [Some item] /\ install model kind obj updated w after.
  Proof. apply fill_vacant. reflexivity. Qed.
  (* Construction can install a whole batch before exposing the
     sequence. This rule is shared by single-item and variadic callers. *)
  Definition complete_build kind (items : list O) w out after :=
    exists mid, create kind (Z.of_nat (length items)) w out mid /\
      match out with
      | Returned obj => install model kind obj (map Some items) mid after /\
                        contents (arrays model) kind after obj = Some items
      | Raised _ => after = mid
      end.
  Definition singleton_build kind item := complete_build kind [item].
End Construction.

Lemma vacant_length {O} n : 0 <= n -> Z.of_nat (length (@vacant O n)) = n.
Proof. intros Hn. unfold vacant. rewrite repeat_length. lia. Qed.

Lemma initialized_no_holes {O} (items : list O) n :
  at_index (map Some items) n <> Some None.
Proof.
  unfold at_index. destruct (n <? 0); [discriminate|].
  rewrite nth_error_map. destruct (nth_error items (Z.to_nat n)); discriminate.
Qed.
