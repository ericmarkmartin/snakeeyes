From Stdlib Require Import List ZArith Lia ssreflect.
From stdpp Require Import gmap.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Length LengthConversion
  LengthHint EffectProgram HintProgram.
Import ListNotations.

(* The source can be both the bound callable and its return value.
   All three occurrences then denote independent owned references. *)
Inductive obj := Meta | Source | Method | Value | TypeFault | Other
               | Negative | Overflow | Iterator | Target | Item.

Global Instance obj_decision : EqDecision obj.
Proof. solve_decision. Defined.

Global Instance obj_countable : Countable obj.
Proof.
  refine (inj_countable' (λ x, match x with
    | Meta => 0 | Source => 1 | Method => 2 | Value => 3 | TypeFault => 4 | Other => 5
    | Negative => 6 | Overflow => 7 | Iterator => 8 | Target => 9 | Item => 10 end)
    (λ i, match i with
    | 0 => Meta | 1 => Source | 2 => Method | 3 => Value | 4 => TypeFault | 5 => Other
    | 6 => Negative | 7 => Overflow | 8 => Iterator | 9 => Target | _ => Item end) _).
  by intros [].
Defined.

Local Open Scope Z_scope.
Inductive route := Ordinary | Missing | Reentered | LenFails | LookupFails
                 | CallFails (error : obj) | Alias | Answer (view : hint_view).
Inductive event :=
| Measure | Lookup | Invoke | Clear (error : obj) | Report (error : obj)
| Release (value : obj) (err : option obj)
| Reserve | Open | Consume (hint : Z).
Definition world := list event.
Definition maximum := 127.
Local Notation len := (length_value maximum).
Definition eight : len := @make_length maximum 8 ltac:(unfold maximum; lia).
Definition ten : len := @make_length maximum 10 ltac:(unfold maximum; lia).
Definition three : len := @make_length maximum 3 ltac:(unfold maximum; lia).

Definition try_len r (_ : obj) : program world (option len) obj := λ w,
  match r with
  | Ordinary => (Returned (Some three), Measure :: w)
  | Reentered => (Raised TypeFault, Measure :: w)
  | LenFails => (Raised Other, Measure :: w)
  | _ => (Returned None,w)
  end.

Definition find_hint r (_ : obj) : program world (option obj) obj := λ w,
  let found :=
    match r with
    | Reentered =>
        (* Clearing the first exception installed a descriptor. *)
        match w with
        | Clear TypeFault :: Measure :: _ => Returned (Some Method)
        | _ => Returned None
        end
    | Missing => Returned None
    | LookupFails => Raised TypeFault
    | Alias => Returned (Some Source)
    | _ => Returned (Some Method)
    end in
  (found, Lookup :: w).

Definition call_hint r f : program world obj obj := λ w,
  (match r with
   | Alias => Returned f
   | CallFails e => Raised e
   | _ => Returned Value
   end, Invoke :: w).

Definition classify r (w : world) x :=
  match r,w,x with
  | Reentered, Release Method None :: _, Value => Integer 2
  | Answer view, _, Value => view
  | _, _, _ => NotInteger
  end.

Definition report e (w : world) := (e, Report e :: w).
Definition release x e (w : world) := Release x e :: w.

Definition scenario r : hint_program world obj obj maximum :=
  HintProgram (try_len r) (find_hint r) (call_hint r) (classify r)
    (λ e, match e with TypeFault => true | _ => false end)
    (λ e w, Clear e :: w) (λ _, report TypeFault)
    (λ fault, report (match fault with NegativeLength => Negative | LengthOverflow => Overflow end))
    release.

Definition observe r default :=
  let answer := run (scenario r) default Source [] in
  (encode_result length_Z (-1) answer.1, rev answer.2).

Example primary_trace :
  observe Ordinary eight = ((3,None),[Measure]) /\
  observe LenFails eight = ((-1,Some Other),[Measure]) /\
  observe Missing ten = ((10,None),[Lookup]) /\
  observe Reentered eight =
    ((2,None),[Measure; Clear TypeFault; Lookup; Invoke; Release Method None; Release Value None]).
Proof. vm_compute. repeat split; reflexivity. Qed.

Example type_fault_scope :
  observe LookupFails eight = ((-1,Some TypeFault),[Lookup]) /\
  observe (CallFails TypeFault) ten =
    ((10,None),[Lookup; Invoke; Release Method (Some TypeFault); Clear TypeFault]) /\
  observe (CallFails Other) eight =
    ((-1,Some Other),[Lookup; Invoke; Release Method (Some Other)]) /\
  observe Alias ten = ((-1,Some TypeFault),
    [Lookup; Invoke; Release Source None; Report TypeFault; Release Source (Some TypeFault)]).
Proof. vm_compute. repeat split; reflexivity. Qed.

Definition accepted := [Lookup; Invoke; Release Method None; Release Value None].
Definition overflowed := [Lookup; Invoke; Release Method None;
                           Report Overflow; Release Value (Some Overflow)].

Example result_validation :
  observe (Answer Declined) eight = ((8,None),accepted) /\
  observe (Answer NotInteger) ten = ((-1,Some TypeFault),
    [Lookup; Invoke; Release Method None; Report TypeFault; Release Value (Some TypeFault)]) /\
  observe (Answer (Integer 0)) eight = ((0,None),accepted) /\
  observe (Answer (Integer 127)) eight = ((127,None),accepted) /\
  observe (Answer (Integer 128)) ten = ((-1,Some Overflow),overflowed) /\
  observe (Answer (Integer (-1))) ten = ((-1,Some Negative),accepted ++ [Report Negative]) /\
  observe (Answer (Integer (-128))) eight = ((-1,Some Negative),accepted ++ [Report Negative]) /\
  observe (Answer (Integer (-129))) ten = ((-1,Some Overflow),overflowed).
Proof. vm_compute. repeat split; reflexivity. Qed.
