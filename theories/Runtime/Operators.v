From Stdlib Require Import List.
From SnakeEyes.Runtime Require Import Result.
Import ListNotations.

Inductive binary_operator :=
| Add | Subtract | Multiply | MatrixMultiply | FloorDivide | TrueDivide
| Remainder | Lshift | Rshift | BitAnd | BitXor | BitOr.
Inductive mode := Ordinary | InPlace.
Inductive binary_request := Binary (op : binary_operator) (how : mode) | Divmod.

(* A slot is an effective runtime handler, which can itself implement
   reflected Python methods. The binding omits a duplicate right slot. *)
Record candidates (Slot : Type) := {
  left_slot : option Slot;
  distinct_right : option Slot;
  strict_subtype : bool
}.

Definition priority {S} (slots : candidates S) :=
  match left_slot _ slots, distinct_right _ slots with
  | Some l, Some r => if strict_subtype _ slots then [r; l] else [l; r]
  | Some l, None => [l]
  | None, Some r => [r]
  | None, None => []
  end.

(* Returned None is a consumed NotImplemented result. Returned (Some x)
   is an accepted result even if x is the Python object None. *)
Section Attempts.
  Context {World Slot Object Exception : Type}.
  Variable invoke : Slot -> World -> api_result (option Object) Exception -> World -> Prop.

  Inductive attempts : list Slot -> World -> api_result (option Object) Exception -> World -> Prop :=
  | Exhausted w : attempts [] w (Returned None) w
  | Accepted s rest w value after : invoke s w (Returned (Some value)) after ->
      attempts (s :: rest) w (Returned (Some value)) after
  | Failed s rest w e after : invoke s w (Raised e) after ->
      attempts (s :: rest) w (Raised e) after
  | Declined s rest w mid out after : invoke s w (Returned None) mid ->
      attempts rest mid out after -> attempts (s :: rest) w out after.

  Lemma first_handler s rest w out after :
    (forall mid, ~ invoke s w (Returned None) mid) ->
    attempts (s :: rest) w out after -> invoke s w out after.
  Proof. intros Hnever Hcall. inversion Hcall; subst; auto. exfalso. eapply Hnever. eassumption. Qed.
End Attempts.

Inductive fallback := Concat | RepeatLeft | RepeatRight | Unsupported.
Definition binary_fallback request (concat repeat_left repeat_right : bool) :=
  match request with
  | Binary Add _ => if concat then Concat else Unsupported
  | Binary Multiply _ =>
      if repeat_left then RepeatLeft else if repeat_right then RepeatRight else Unsupported
  | _ => Unsupported
  end.

(* The binding supplies slot selection and invocation at each phase. In
   particular, ordinary handlers are selected after an in-place decline.
   A sequence fallback includes index conversion and any resulting callbacks. *)
Record operator_model (W O S E : Type) := {
  inplace_slot : binary_operator -> O -> W -> option S;
  binary_slots : binary_request -> O -> O -> W -> candidates S;
  invoke_binary : binary_request -> O -> O -> S -> W -> api_result (option O) E -> W -> Prop;
  can_concat : mode -> W -> O -> bool;
  can_repeat : mode -> W -> O -> bool;
  finish_binary : binary_request -> fallback -> O -> O -> W -> api_result O E -> W -> Prop
}.

Arguments inplace_slot {W O S E} _.
Arguments binary_slots {W O S E} _.
Arguments invoke_binary {W O S E} _.
Arguments can_concat {W O S E} _.
Arguments can_repeat {W O S E} _.
Arguments finish_binary {W O S E} _.

Definition one_slot {S} (s : option S) : list S :=
  match s with Some handler => [handler] | None => [] end.

Section Phase.
  Context {W O S E : Type}.
  Variable invoke : S -> W -> api_result (option O) E -> W -> Prop.

  (* Continue to another phase only on NotImplemented, carrying forward
     every effect of the handlers already tried. *)
  Inductive phase (handlers : list S) (w : W)
      (otherwise : W -> api_result O E -> W -> Prop) : api_result O E -> W -> Prop :=
  | PhaseValue result after :
      attempts invoke handlers w (Returned (Some result)) after ->
      phase handlers w otherwise (Returned result) after
  | PhaseError e after :
      attempts invoke handlers w (Raised e) after ->
      phase handlers w otherwise (Raised e) after
  | PhaseNext mid out after :
      attempts invoke handlers w (Returned None) mid ->
      otherwise mid out after -> phase handlers w otherwise out after.

End Phase.

Section Operators.
  Context {W O S E : Type}.
  Variable model : operator_model W O S E.
  Variable request : binary_request.
  Variable x y : O.

  Definition inplace_handlers w :=
    match request with
    | Binary op InPlace => one_slot (inplace_slot model op x w)
    | _ => []
    end.

  Definition fallback_at w :=
    let how := match request with Binary _ mode => mode | Divmod => Ordinary end in
    binary_fallback request (can_concat model how w x)
      (can_repeat model how w x) (can_repeat model Ordinary w y).

  Definition fallback_call w out after :=
    finish_binary model request (fallback_at w) x y w out after /\
    match out with Returned _ => fallback_at w <> Unsupported | Raised _ => True end.

  Definition ordinary_call w :=
    phase (invoke_binary model request x y) (priority (binary_slots model request x y w)) w fallback_call.

  Definition binary_call w :=
    phase (invoke_binary model request x y) (inplace_handlers w) w ordinary_call.
End Operators.

(* A ternary power operation consults the modulus handler only after the
   first two handlers decline. Selection of that handler uses the world
   after their callbacks and the binding's duplicate-slot filter. *)
Record power_model (W O S E : Type) := {
  inplace_power : W -> O -> option S;
  power_pair : W -> O -> O -> candidates S;
  modulus_slot : candidates S -> W -> O -> option S;
  invoke_power : O -> O -> O -> S -> W -> api_result (option O) E -> W -> Prop;
  unsupported_power : O -> O -> O -> W -> E -> W -> Prop
}.

Section Power.
  Context {W O S E : Type}.
  Variable model : power_model W O S E.
  Variable how : mode.
  Variable x y z : O.

  Let invoke := invoke_power _ _ _ _ model x y z.
  Definition reject_power w (out : api_result O E) after :=
    exists e, out = Raised e /\ unsupported_power _ _ _ _ model x y z w e after.

  Definition power_ordinary w :=
    let pair := power_pair _ _ _ _ model w x y in
    phase invoke (priority pair) w (fun mid =>
      phase invoke (one_slot (modulus_slot _ _ _ _ model pair mid z)) mid reject_power).

  Definition power_call w :=
    let first := match how with
                 | InPlace => one_slot (inplace_power _ _ _ _ model w x)
                 | Ordinary => []
                 end in
    phase invoke first w power_ordinary.
End Power.
