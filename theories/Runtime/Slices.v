From Stdlib Require Import ZArith List Lia.
From SnakeEyes.Runtime Require Import Result Indexed.
Import ListNotations.
Local Open Scope bool_scope.

(* PayloadSlice C getters clip negative bounds to zero. A mapping subscript
   instead receives a slice with the original, possibly negative, bounds. *)
Definition low {O} (xs : list O) (i : Z) := Nat.min (length xs) (Z.to_nat i).
Definition high {O} (xs : list O) i j := Nat.max (low xs i) (low xs j).
Definition segment {O} (xs : list O) i j :=
  firstn (high xs i j - low xs i) (skipn (low xs i) xs).
Definition splice {O} (xs : list O) i j replacement :=
  firstn (low xs i) xs ++ replacement ++ skipn (high xs i j) xs.

Lemma splice_length {O} (xs : list O) i j replacement :
  length (splice xs i j replacement) + length (segment xs i j) =
    length xs + length replacement.
Proof.
  unfold splice, segment, high, low.
  rewrite !length_app, !length_firstn, !length_skipn. lia.
Qed.

Inductive slice_api := MappingSlice | PayloadSlice (kind : array_kind).

Record slice_model (W O E : Type) := {
  arrays : array_model W O E;
  new_slice : option O -> option O -> option O -> W -> api_result O E -> W -> Prop;
  is_slice : W -> O -> option O -> option O -> option O -> Prop;
  exact_tuple : W -> O -> bool;
  copy_segment : array_kind -> O -> list O -> W -> api_result O E -> W -> Prop;
  subscript : O -> Z -> Z -> W -> api_result O E -> W -> Prop;
  assign_slice : O -> Z -> Z -> option O -> W -> api_result unit E -> W -> Prop;
  prepare : O -> O -> W -> api_result (list O) E -> W -> Prop;
  resize_error : O -> W -> E -> W -> Prop;
  cleanup : list O -> W -> W -> Prop
}.
Arguments arrays {W O E} _.
Arguments new_slice {W O E} _.
Arguments is_slice {W O E} _.
Arguments exact_tuple {W O E} _.
Arguments copy_segment {W O E} _.
Arguments subscript {W O E} _.
Arguments assign_slice {W O E} _.
Arguments prepare {W O E} _.
Arguments resize_error {W O E} _.
Arguments cleanup {W O E} _.

Section Slices.
  Context {W O E : Type}.
  Variable model : slice_model W O E.

  Definition create start stop step w out after :=
    new_slice model start stop step w out after /\
    match out with Returned obj => is_slice model after obj start stop step | _ => True end.

  Definition typed kind w x := exists xs, contents (arrays model) kind w x = Some xs.
  Definition allowed api w x := match api with MappingSlice => True | PayloadSlice k => typed k w x end.

  Definition slice_get api x i j w out after :=
    match api with
    | MappingSlice => subscript model x i j w out after
    | PayloadSlice k => exists xs, contents (arrays model) k w x = Some xs /\
        if (match k with ListPayload => false | TuplePayload => exact_tuple model w x end)
           && (i <=? 0)%Z && (Z.of_nat (length xs) <=? j)%Z
        then out = Returned x /\ after = w
        else copy_segment model k x (segment xs i j) w out after /\
          match out with
          | Returned y => contents (arrays model) k after y = Some (segment xs i j)
          | Raised _ => True
          end
    end.

  Definition prepare_items x input w out after :=
    match input with
    | None => out = Returned [] /\ after = w
    | Some y => prepare model x y w out after
    end.

  (* The replacement iterable may mutate the target. Clip against its
     length after conversion. Retired items are dropped after the commit. *)
  Inductive list_splice (x : O) (i j : Z) (input : option O) (w : W) : api_result unit E -> W -> Prop :=
  | PrepareFailed e after : prepare_items x input w (Raised e) after ->
      list_splice x i j input w (Raised e) after
  | ResizeFailed ys mid e after : prepare_items x input w (Returned ys) mid ->
      resize_error model x mid e after -> list_splice x i j input w (Raised e) after
  | Spliced ys mid xs installed after : prepare_items x input w (Returned ys) mid ->
      contents (arrays model) ListPayload mid x = Some xs ->
      committed (arrays model) x mid (splice xs i j ys) installed ->
      cleanup model (segment xs i j) installed after -> list_splice x i j input w (Returned tt) after.
End Slices.
