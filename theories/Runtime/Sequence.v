From Stdlib Require Import ZArith List.
From SnakeEyes.Runtime Require Import Result Operators Protocol Indexed.
Import ListNotations.

Inductive operand (O : Type) := ConcatWith (other : O) | RepeatBy (count : Z).
Arguments ConcatWith {O} _.
Arguments RepeatBy {O} _.
Inductive path := Direct (how : mode) | Numeric (how : mode) | Rejected.

Record sequence_ops (W O E : Type) := {
  has_slot : mode -> bool -> W -> O -> bool;
  features : W -> O -> capability -> bool;
  apply_sequence : path -> O -> operand O -> W -> api_result O E -> W -> Prop;
  exact : array_kind -> W -> O -> bool;
  acquire : O -> W -> api_result O E -> W -> Prop;
  type_error : E -> bool;
  replace_error : list Z -> E -> W -> E -> W -> Prop;
  to_list_and_release : O -> W -> api_result O E -> W -> Prop
}.
Arguments has_slot {W O E} _.
Arguments features {W O E} _.
Arguments apply_sequence {W O E} _.
Arguments exact {W O E} _.
Arguments acquire {W O E} _.
Arguments type_error {W O E} _.
Arguments replace_error {W O E} _.
Arguments to_list_and_release {W O E} _.

Section Sequence.
  Context {W O E : Type}.
  Variable model : sequence_ops W O E.

  (* A sequence slot takes precedence. Numeric fallback is available only
     when the receiver (and the other concatenand) pass PySequence_Check. *)
  Definition select_path how x (arg : operand O) w :=
    let concat := match arg with ConcatWith _ => true | RepeatBy _ => false end in
    let inplace := match how with InPlace => has_slot model InPlace concat w x | _ => false end in
    let seq o := supports CheckSequence (features model w o) in
    if inplace then Direct InPlace else if has_slot model Ordinary concat w x then Direct Ordinary
    else if andb (seq x) (match arg with ConcatWith y => seq y | RepeatBy _ => true end)
         then Numeric how else Rejected.

  Definition combine_sequence how x arg w out after :=
    let route := select_path how x arg w in
    apply_sequence model route x arg w out after /\
    match out with Returned _ => route <> Rejected | Raised _ => True end.

  Definition fast_input w x := orb (exact model ListPayload w x) (exact model TuplePayload w x).

  (* Replace only a TypeError from acquiring the iterator. A failure while
     iterating retains the original exception and includes iterator cleanup. *)
  Inductive fast_slow (x : O) (message : list Z) (w : W) : api_result O E -> W -> Prop :=
  | FastNotIterable e mid replacement after :
      acquire model x w (Raised e) mid -> type_error model e = true ->
      replace_error model message e mid replacement after -> fast_slow x message w (Raised replacement) after
  | FastError e after : acquire model x w (Raised e) after -> type_error model e = false ->
      fast_slow x message w (Raised e) after
  | FastIter it mid out after : acquire model x w (Returned it) mid ->
      to_list_and_release model it mid out after ->
      (match out with Returned result => exact model ListPayload after result = true | _ => True end) ->
      fast_slow x message w out after.

  Definition fast x message w out after :=
    if fast_input w x then out = Returned x /\ after = w else fast_slow x message w out after.
End Sequence.
