From Stdlib Require Import List ZArith ssreflect.
From stdpp Require Import base decidable.
From SnakeEyes.Runtime Require Import Result Effects Calls.
Import ListNotations.

(* A refinement of the two type-test operations in call_model. The
   callback boundaries include descriptors and the optional __class__
   lookup. The abstract __bases__ walk for class-like objects remains
   a runtime operation. *)
Record check_model (W O E : Type) := {
  base : call_model W O E;
  metatype : O;
  class_object : W -> O -> bool;
  class_iff : forall w x, class_object w x = true <-> is_type base w x;
  plain_class : forall w x, actual_type base w x = metatype -> class_object w x = true;
  subtype_refl : forall w x, is_type base w x -> subtype base w x x = true;
  (* A tuple's entries or the argument tuple of a union, in order. *)
  group : W -> O -> option (list O);
  lookup_class : O -> effect W (option O) E;
  abstract_test : type_test -> O -> O -> effect W bool E;
  lookup_checker : type_test -> O -> effect W (option O) E;
  invoke_checker : O -> O -> effect W O E;
  truth : O -> effect W bool E;
  release : O -> option E -> W -> W -> Prop;
  enter : type_test -> effect W unit E;
  leave : type_test -> option E -> W -> W -> Prop
}.
Arguments base {W O E} _.
Arguments metatype {W O E} _.
Arguments class_object {W O E} _.
Arguments class_iff {W O E} _.
Arguments plain_class {W O E} _.
Arguments subtype_refl {W O E} _.
Arguments group {W O E} _.
Arguments lookup_class {W O E} _.
Arguments abstract_test {W O E} _.
Arguments lookup_checker {W O E} _.
Arguments invoke_checker {W O E} _.
Arguments truth {W O E} _.
Arguments release {W O E} _.
Arguments enter {W O E} _.
Arguments leave {W O E} _.

Inductive check_route (O : Type) :=
| ExactInstance
| PlainType
| Grouped (classes : list O)
| SpecialCheck.
Arguments ExactInstance {O}.
Arguments PlainType {O}.
Arguments Grouped {O} _.
Arguments SpecialCheck {O}.

Section Check.
  Context {W O E : Type} `{!EqDecision O}.
  Variable model : check_model W O E.
  Let cm := base model.

  Definition ordinary_route w target : check_route O :=
    if bool_decide (actual_type cm w target = metatype model) then PlainType
    else match group model w target with Some entries => Grouped entries | None => SpecialCheck end.

  (* Exact instance identity precedes even a custom metaclass. A
     subclass test has no such shortcut for custom metaclasses. *)
  Definition route kind x target w :=
    match kind with
    | InstanceTest => if bool_decide (actual_type cm w x = target)
                      then ExactInstance else ordinary_route w target
    | SubclassTest => ordinary_route w target
    end.

  Definition apparent_class x target : effect W bool E :=
    chain (lookup_class model x) (fun found =>
      match found with
      | None => succeed false
      | Some cls => fun w => cleanup (release model) cls
          (succeed (if bool_decide (cls = actual_type cm w x) then false
                    else class_object model w cls && subtype cm w cls target)) w
      end).

  Definition ordinary kind x target : effect W bool E :=
    fun w =>
      if class_object model w target then
        match kind with
        | InstanceTest =>
            if bool_decide (actual_type cm w x = target) then succeed true w
            else if subtype cm w (actual_type cm w x) target then succeed true w
            else apparent_class x target w
        | SubclassTest =>
            if class_object model w x then succeed (subtype cm w x target) w
            else abstract_test model kind x target w
        end
      else abstract_test model kind x target w.

  (* The recursive guard surrounds the call. The bound checker is
     released before truth conversion, even on failure to enter. *)
  Definition invoke kind checker x : effect W bool E :=
    let guarded := chain (enter model kind)
      (fun _ => cleanup (fun _ => leave model kind) tt (invoke_checker model checker x)) in
    chain (cleanup (release model) checker guarded)
      (fun answer => cleanup (release model) answer (truth model answer)).

  Definition special kind x target : effect W bool E :=
    chain (lookup_checker model kind target) (fun found =>
      match found with
      | None => ordinary kind x target
      | Some checker => invoke kind checker x
      end).

  (* An unsuccessful member can change the methods or hierarchy used
     for the next member. Stop at the first match or pending exception. *)
  Inductive check (kind : type_test) (x : O) : O -> effect W bool E :=
  | Exact target w : route kind x target w = ExactInstance ->
      check kind x target w (Returned true) w
  | Ordinary target w out after : route kind x target w = PlainType ->
      ordinary kind x target w out after -> check kind x target w out after
  | Special target w out after : route kind x target w = SpecialCheck ->
      special kind x target w out after -> check kind x target w out after
  | GuardError target w entries e after : route kind x target w = Grouped entries ->
      enter model kind w (Raised e) after -> check kind x target w (Raised e) after
  | Members target w entries start out mid after : route kind x target w = Grouped entries ->
      enter model kind w (Returned tt) start -> check_list kind x entries start out mid ->
      leave model kind (pending out) mid after -> check kind x target w out after
  with check_list (kind : type_test) (x : O) : list O -> effect W bool E :=
  | Empty w : check_list kind x [] w (Returned false) w
  | Stop target rest w out after : check kind x target w out after ->
      out <> Returned false -> check_list kind x (target :: rest) w out after
  | More target rest w mid out after : check kind x target w (Returned false) mid ->
      check_list kind x rest mid out after -> check_list kind x (target :: rest) w out after.

  Definition tested_calls : call_model W O E :=
    {| tuple_args := tuple_args cm; dict_args := dict_args cm; dispatch := dispatch cm;
       Calls.invoke := Calls.invoke cm; actual_type := actual_type cm; is_type := is_type cm;
       flags := flags cm; subtype := subtype cm; test_type := check;
       type_field_value := type_field_value cm; is_text := is_text cm |}.

  Lemma exact_instance x target w out after :
    actual_type cm w x = target ->
    check InstanceTest x target w out after -> out = Returned true /\ after = w.
  Proof.
    intros Htype Htest. have Hroute : route InstanceTest x target w = ExactInstance.
    { rewrite /route. case_bool_decide; congruence. }
    inversion Htest; subst; auto; congruence.
  Qed.

  Lemma exact_instance_head x target rest w out after :
    actual_type cm w x = target ->
    check_list InstanceTest x (target :: rest) w out after ->
    out = Returned true /\ after = w.
  Proof.
    intros Htype Hlist. inversion Hlist; subst;
      match goal with H : check InstanceTest _ _ _ _ _ |- _ =>
        apply exact_instance in H; [|reflexivity] end; intuition congruence.
  Qed.

  Lemma special_check kind x target w out after :
    route kind x target w = SpecialCheck ->
    (check kind x target w out after <-> special kind x target w out after).
  Proof.
    intros Hroute. split; [intros H; inversion H; subst; congruence|by apply Special].
  Qed.

  Lemma plain_subclass x target w out after :
    actual_type cm w target = metatype model -> is_type cm w x ->
    check SubclassTest x target w out after ->
    out = Returned (subtype cm w x target) /\ after = w.
  Proof.
    intros Hmeta Hx Htest. have Hroute : route SubclassTest x target w = PlainType.
    { rewrite /route /ordinary_route. case_bool_decide; congruence. }
    inversion Htest; subst; try congruence.
    match goal with H : ordinary _ _ _ _ _ _ |- _ =>
      rewrite /ordinary (plain_class model w target Hmeta) (proj2 (class_iff model w x) Hx) in H;
      exact H end.
  Qed.

  Lemma instance_miss x target w out after :
    actual_type cm w target = metatype model ->
    actual_type cm w x <> target -> subtype cm w (actual_type cm w x) target = false ->
    check InstanceTest x target w out after <-> apparent_class x target w out after.
  Proof.
    intros Hmeta Hneq Hsub. have Hroute : route InstanceTest x target w = PlainType.
    { rewrite /route /ordinary_route. repeat case_bool_decide; congruence. }
    have Hplain : ordinary InstanceTest x target w = apparent_class x target w.
    { rewrite /ordinary (plain_class model w target Hmeta) Hsub.
      case_bool_decide; congruence. }
    split.
    - intros Htest. inversion Htest; subst; congruence.
    - intros H. apply Ordinary; [assumption|]. by rewrite Hplain.
  Qed.
End Check.

Section Field.
  Context {W O E : Type}.
  Variable model : call_model W O E.
  Variable release_type : O -> option E -> W -> W -> Prop.

  (* The type getter supplies the actual class, which need not match
     the object returned by a user-defined __class__ property. *)
  Definition inspect_type field x : effect W O E :=
    fun w out after =>
      let cls := actual_type model w x in
      is_type model w cls /\ cleanup release_type cls (field_call model field cls) w out after.

  Lemma inspect_success field x w y after :
    field <> ModuleName -> inspect_type field x w (Returned y) after ->
    exists mid, is_text model mid y /\ release_type (actual_type model w x) None mid after.
  Proof.
    intros Hfield [_ [mid [[_ Htext] Hdrop]]].
    exists mid. destruct field; simpl in *; auto; congruence.
  Qed.
End Field.
