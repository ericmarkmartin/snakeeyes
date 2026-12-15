From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects Operators.

(* The numerical slot identities here denote effective handlers. A
   shared Python slot may itself dispatch both normal and reflected
   methods. This selection profile follows CPython 3.13.15 abstract.c. *)
Section Distinct.
  Context {S : Type} `{EqDecision S}.

  Definition unique_pair (same subtype : bool) (lhs rhs : option S) : candidates S :=
    {| left_slot := lhs;
       distinct_right := if same then None else if bool_decide (rhs = lhs) then None else rhs;
       strict_subtype := subtype |}.

  Lemma same_class_slots subtype left right :
    priority (unique_pair true subtype left right) = one_slot left.
  Proof. by destruct left. Qed.

  Lemma shared_handler same subtype slot :
    priority (unique_pair same subtype (Some slot) (Some slot)) = [slot].
  Proof. destruct same; first done. by rewrite /unique_pair bool_decide_true. Qed.

  Lemma priority_distinct left right :
    left ≠ right ->
    priority (unique_pair false true (Some left) (Some right)) = [right;left] /\
    priority (unique_pair false false (Some left) (Some right)) = [left;right].
  Proof. intros Hneq. rewrite /unique_pair bool_decide_false; [congruence|done]. Qed.

  Lemma unique_handlers same subtype left right :
    NoDup (priority (unique_pair same subtype left right)).
  Proof.
    rewrite /unique_pair. destruct same, subtype, left as [l|], right as [r|];
      simpl; repeat case_bool_decide; simpl; repeat constructor; rewrite ?elem_of_cons ?elem_of_nil; naive_solver.
  Qed.

  (* After a priority right-hand attempt, ternary_op resets its saved
     right slot to NULL. A matching modulus slot can then be tried. *)
  Definition residual_right (pair : candidates S) :=
    match left_slot _ pair with
    | Some _ => if strict_subtype _ pair then None else distinct_right _ pair
    | None => distinct_right _ pair
    end.
  Definition modulus_handler (pair : candidates S) (candidate : option S) :=
    if bool_decide (candidate = left_slot _ pair \/ candidate = residual_right pair)
    then None else candidate.

  Lemma modulus_selected pair candidate slot :
    modulus_handler pair candidate = Some slot <->
    candidate = Some slot /\ Some slot ≠ left_slot _ pair /\ Some slot ≠ residual_right pair.
  Proof. rewrite /modulus_handler. case_bool_decide; naive_solver. Qed.

  Lemma modulus_reentry left right :
    left ≠ right ->
    modulus_handler (unique_pair false true (Some left) (Some right)) (Some right) = Some right /\
    modulus_handler (unique_pair false false (Some left) (Some right)) (Some right) = None.
  Proof.
    intros Hneq. rewrite /unique_pair bool_decide_false; first congruence.
    split.
    - apply modulus_selected. unfold residual_right. simpl. split; first done. split; congruence.
    - rewrite /modulus_handler bool_decide_true; last done. by right.
  Qed.
End Distinct.

Record operator_types (W O : Type) := OperatorTypes {
  same_operand_type : W -> O -> O -> bool;
  derived_operand : W -> O -> O -> bool
}.
Arguments same_operand_type {W O} _.
Arguments derived_operand {W O} _.

Definition operator_pair {W O S : Type} `{EqDecision S}
    (types : operator_types W O) (lookup : W -> O -> option S) w x y :=
  unique_pair (same_operand_type types w x y) (derived_operand types w x y)
    (lookup w x) (lookup w y).

Record power_slots (W O S E : Type) := PowerSlots {
  power_types : operator_types W O;
  power_handler : W -> O -> option S;
  inplace_power_handler : W -> O -> option S;
  call_power : O -> O -> O -> S -> effect W (option O) E;
  power_error : O -> O -> O -> W -> E -> W -> Prop
}.
Arguments power_types {W O S E} _.
Arguments power_handler {W O S E} _.
Arguments inplace_power_handler {W O S E} _.
Arguments call_power {W O S E} _.
Arguments power_error {W O S E} _.

Definition slot_power {W O S E : Type} `{EqDecision S}
    (slots : power_slots W O S E) : power_model W O S E := {|
  inplace_power := inplace_power_handler slots;
  power_pair := operator_pair (power_types slots) (power_handler slots);
  modulus_slot := λ pair mid z, modulus_handler pair (power_handler slots mid z);
  invoke_power := call_power slots;
  unsupported_power := power_error slots
|}.

(* An absent sequence table is distinguishable from a table without
   a repeat handler. The in-place multiply path inspects that difference. *)
Record sequence_slots (S : Type) := SequenceSlots {
  sequence_concat : option S;
  sequence_iconcat : option S;
  sequence_repeat : option S;
  sequence_irepeat : option S
}.
Arguments SequenceSlots {S} _ _ _ _.
Arguments sequence_concat {S} _.
Arguments sequence_iconcat {S} _.
Arguments sequence_repeat {S} _.
Arguments sequence_irepeat {S} _.

Inductive sequence_route (S : Type) :=
| ConcatenateWith (handler : S)
| RepeatWith (reverse : bool) (handler : S)
| NoSequence.
Arguments ConcatenateWith {S} _.
Arguments RepeatWith {S} _ _.
Arguments NoSequence {S}.

Definition request_mode request :=
  match request with Binary _ how => how | Divmod => Ordinary end.
Definition ordinary_request request :=
  match request with Binary op _ => Binary op Ordinary | Divmod => Divmod end.

Section SequenceChoice.
  Context {S : Type}.
  Implicit Types (table left right : option (sequence_slots S)).

  Definition preferred_slot how (regular inplace : option S) :=
    match how, inplace with InPlace, Some s => Some s | _, _ => regular end.

  Definition concat_slot how table :=
    match table with
    | None => None
    | Some t => preferred_slot how (sequence_concat t) (sequence_iconcat t)
    end.
  Definition repeat_slot how table :=
    match table with
    | None => None
    | Some t => preferred_slot how (sequence_repeat t) (sequence_irepeat t)
    end.
  Definition slot_present (slot : option S) := match slot with Some _ => true | None => false end.

  Definition sequence_choice request route left right : sequence_route S :=
    let how := request_mode request in
    match route with
    | Unsupported => NoSequence
    | Concat => match concat_slot how left with
        | Some s => ConcatenateWith s | None => NoSequence end
    | RepeatLeft => match repeat_slot how left with
        | Some s => RepeatWith false s | None => NoSequence end
    | RepeatRight => match how, left, repeat_slot Ordinary right with
        | InPlace, Some _, _ => NoSequence
        | _, _, Some s => RepeatWith true s
        | _, _, None => NoSequence end
    end.

  Definition sequence_plan request left right :=
    let how := request_mode request in
    let route := binary_fallback request (slot_present (concat_slot how left))
      (slot_present (repeat_slot how left)) (slot_present (repeat_slot Ordinary right)) in
    sequence_choice request route left right.

  Lemma concat_selected how left right slot :
    concat_slot how left = Some slot ->
    sequence_plan (Binary Add how) left right = ConcatenateWith slot.
  Proof. intros Hslot. by rewrite /sequence_plan /= Hslot /sequence_choice /= Hslot. Qed.

  Lemma repeat_selected how left right slot :
    repeat_slot how left = Some slot ->
    sequence_plan (Binary Multiply how) left right = RepeatWith false slot.
  Proof. intros Hslot. by rewrite /sequence_plan /= Hslot /sequence_choice /= Hslot. Qed.

  Lemma right_repeat left right slot :
    repeat_slot Ordinary left = None -> repeat_slot Ordinary right = Some slot ->
    sequence_plan (Binary Multiply Ordinary) left right = RepeatWith true slot.
  Proof. intros Hleft Hright. by rewrite /sequence_plan /= Hleft Hright /sequence_choice /= Hright. Qed.

  Lemma right_repeat_inplace right slot :
    repeat_slot Ordinary right = Some slot ->
    sequence_plan (Binary Multiply InPlace) None right = RepeatWith true slot.
  Proof. intros Hright. by rewrite /sequence_plan /= Hright /sequence_choice /= Hright. Qed.

  Lemma present_table_blocks_right t right :
    repeat_slot InPlace (Some t) = None ->
    sequence_plan (Binary Multiply InPlace) (Some t) right = NoSequence.
  Proof.
    intros Hleft. rewrite /sequence_plan /request_mode Hleft.
    by destruct (repeat_slot Ordinary right).
  Qed.
End SequenceChoice.


Record arithmetic_slots (W O S E : Type) := ArithmeticSlots {
  numeric_types : operator_types W O;
  ordinary_handler : binary_request -> W -> O -> option S;
  inplace_handler : binary_operator -> W -> O -> option S;
  call_numeric : binary_request -> O -> O -> S -> effect W (option O) E;
  sequence_table : W -> O -> option (sequence_slots S);
  call_concat : S -> O -> O -> effect W O E;
  repeat_count : O -> effect W Z E;
  call_repeat : S -> O -> Z -> effect W O E;
  binary_error : binary_request -> O -> O -> W -> E -> W -> Prop
}.
Arguments numeric_types {W O S E} _.
Arguments ordinary_handler {W O S E} _.
Arguments inplace_handler {W O S E} _.
Arguments call_numeric {W O S E} _.
Arguments sequence_table {W O S E} _.
Arguments call_concat {W O S E} _.
Arguments repeat_count {W O S E} _.
Arguments call_repeat {W O S E} _.
Arguments binary_error {W O S E} _.

Section Arithmetic.
  Context {W O S E : Type} `{EqDecision S}.
  Variable slots : arithmetic_slots W O S E.
  Local Notation table := (sequence_table slots).

  Definition no_operator request x y : effect W O E :=
    λ w out after, exists e, out = Raised e /\ binary_error slots request x y w e after.

  (* Capture the repeat slot before converting the count. The latter
     may raise or mutate either operand through __index__. *)
  Definition run_sequence request route x y : effect W O E :=
    match route with
    | ConcatenateWith s => call_concat slots s x y
    | RepeatWith false s => chain (repeat_count slots y) (call_repeat slots s x)
    | RepeatWith true s => chain (repeat_count slots x) (call_repeat slots s y)
    | NoSequence => no_operator request x y
    end.

  Definition slot_operators : operator_model W O S E := {|
    inplace_slot := λ op x w, inplace_handler slots op w x;
    binary_slots := λ request x y w, operator_pair (numeric_types slots)
      (ordinary_handler slots (ordinary_request request)) w x y;
    invoke_binary := call_numeric slots;
    can_concat := λ how w x, slot_present (concat_slot how (table w x));
    can_repeat := λ how w x, slot_present (repeat_slot how (table w x));
    finish_binary := λ request route x y w, run_sequence request
      (sequence_choice request route (table w x) (table w y)) x y w
  |}.

  Definition sequence_at request x y w := sequence_plan request (table w x) (table w y).

  Lemma sequence_exact request x y w out after :
    fallback_call slot_operators request x y w out after <->
    run_sequence request (sequence_at request x y w) x y w out after.
  Proof.
    change (fallback_call slot_operators request x y w out after <->
      finish_binary slot_operators request (fallback_at slot_operators request x y w) x y w out after).
    split; first by intros [H _]. intros Hrun. split; first done.
    destruct out as [v|e]; last done. intros Hunsupported. rewrite Hunsupported in Hrun.
    by destruct Hrun as (err & Hbad & _).
  Qed.

  Lemma repeat_right_exact how x y w s out after :
    sequence_at (Binary Multiply how) x y w = RepeatWith true s ->
    fallback_call slot_operators (Binary Multiply how) x y w out after <->
    (exists err, repeat_count slots x w (Raised err) after /\ out = Raised err) \/
    (exists count mid, repeat_count slots x w (Returned count) mid /\
       call_repeat slots s y count mid out after).
  Proof.
    intros Hroute. rewrite sequence_exact Hroute /run_sequence /chain. split.
    - intros ([count|e] & mid & Hcount & Hnext).
      + right. by exists count, mid.
      + destruct Hnext as [-> ->]. left. by exists e.
    - intros [(e & Hcount & ->)|(count & mid & Hcount & Hcall)].
      + by exists (Raised e), after.
      + by exists (Returned count), mid.
  Qed.

  Lemma blocked_inplace x y w t out after :
    table w x = Some t -> repeat_slot InPlace (Some t) = None ->
    fallback_call slot_operators (Binary Multiply InPlace) x y w out after <->
    exists e, out = Raised e /\ binary_error slots (Binary Multiply InPlace) x y w e after.
  Proof.
    intros Htable Hrepeat. by rewrite sequence_exact /sequence_at Htable
      (present_table_blocks_right _ _ Hrepeat).
  Qed.
End Arithmetic.
