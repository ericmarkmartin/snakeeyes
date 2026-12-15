From Stdlib Require Import ssreflect.
From stdpp Require Import base decidable list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Calls.

(* Only the built-in type object has the one-argument type query. A
   metaclass that inherits type's call slot still uses its creator. *)
Inductive type_form (O : Type) :=
| SingleArgument (x : O)
| ThreeArguments
| OtherArguments.
Arguments SingleArgument {O} _.
Arguments ThreeArguments {O}.
Arguments OtherArguments {O}.

Definition type_arguments {O : Type} (positional : list O) (empty_keywords : bool) :=
  match positional with
  | [x] => if empty_keywords then SingleArgument x else OtherArguments
  | [_;_;_] => ThreeArguments
  | _ => OtherArguments
  end.

Inductive creation_error := WrongTypeArity | NoCreator.
Inductive creation_route (O N : Type) :=
| InspectArgument (x : O)
| CreationFailure (fault : creation_error)
| Construct (create : N).
Arguments InspectArgument {O N} _.
Arguments CreationFailure {O N} _.
Arguments Construct {O N} _.

(* A describes the invocation's arguments. It may contain handles to a
   tuple and keyword dictionary or a logical vector of argument values.
   Slot implementations include call-result validation. *)
Record constructor_model (W O A N I E : Type) := ConstructorModel {
  constructor_types : call_model W O E;
  builtin_type : O;
  argument_form : W -> A -> type_form O;
  creator_slot : W -> O -> option N;
  invoke_creator : N -> O -> A -> effect W O E;
  initializer_slot : W -> O -> option I;
  invoke_initializer : I -> O -> A -> effect W unit E;
  creation_fault : creation_error -> O -> A -> W -> E -> W -> Prop;
  release_created : O -> option E -> W -> W -> Prop
}.
Arguments constructor_types {W O A N I E} _.
Arguments builtin_type {W O A N I E} _.
Arguments argument_form {W O A N I E} _.
Arguments creator_slot {W O A N I E} _.
Arguments invoke_creator {W O A N I E} _.
Arguments initializer_slot {W O A N I E} _.
Arguments invoke_initializer {W O A N I E} _.
Arguments creation_fault {W O A N I E} _.
Arguments release_created {W O A N I E} _.

Section Creation.
  Context {W O A N I E : Type} `{!EqDecision O}.
  Variable model : constructor_model W O A N I E.
  Local Notation types := (constructor_types model).
  Local Notation actual := (actual_type types).
  Local Notation create := (invoke_creator model).
  Local Notation init := (invoke_initializer model).
  Local Notation drop := (release_created model).

  Definition choose_creator cls w : creation_route O N :=
    match creator_slot model w cls with
    | None => CreationFailure NoCreator
    | Some new => Construct new
    end.

  Definition creation_choice cls args w :=
    if bool_decide (cls = builtin_type model) then
      match argument_form model w args with
      | SingleArgument x => InspectArgument x
      | ThreeArguments => choose_creator cls w
      | OtherArguments => CreationFailure WrongTypeArity
      end
    else choose_creator cls w.

  (* Inspect the class of the returned object in the post-creation
     world. This uses the runtime subtype relation directly, bypassing
     metaclass __instancecheck__ and user-defined __class__. *)
  Definition actual_instance cls obj w :=
    bool_decide (actual w obj = cls) || subtype types w (actual w obj) cls.

  Definition choose_initializer cls obj w :=
    if actual_instance cls obj w then initializer_slot model w (actual w obj) else None.

  Definition initialize_or_drop slot obj args : effect W O E := λ w out after,
    exists status mid, init slot obj args w status mid /\
    match status with
    | Returned _ => out = Returned obj /\ after = mid
    | Raised e => out = Raised e /\ drop obj (Some e) mid after
    end.

  Definition finish_creation cls args obj : effect W O E := λ w,
    match choose_initializer cls obj w with
    | None => succeed obj w
    | Some slot => initialize_or_drop slot obj args w
    end.

  Definition creation_step route cls args : effect W O E :=
    match route with
    | InspectArgument x => λ w, succeed (actual w x) w
    | CreationFailure fault => reject (creation_fault model fault cls args)
    | Construct new => chain (create new cls args) (finish_creation cls args)
    end.

  Definition type_call cls args : effect W O E := λ w,
    creation_step (creation_choice cls args w) cls args w.

  Lemma type_query args w x :
    argument_form model w args = SingleArgument x ->
    effect_at (type_call (builtin_type model) args) w (Returned (actual w x)) w.
  Proof.
    intros Hform out after. rewrite /type_call /creation_choice bool_decide_true // Hform. done.
  Qed.

  Lemma type_wrong_arity args w out after :
    argument_form model w args = OtherArguments ->
    type_call (builtin_type model) args w out after <->
      reject (creation_fault model WrongTypeArity (builtin_type model) args) w out after.
  Proof. intros Hform. by rewrite /type_call /creation_choice bool_decide_true // Hform. Qed.

  Lemma user_type cls args w :
    cls ≠ builtin_type model -> creation_choice cls args w = choose_creator cls w.
  Proof. intros Hne. by rewrite /creation_choice bool_decide_false. Qed.

  Lemma exact_initializer cls obj w :
    actual w obj = cls -> choose_initializer cls obj w = initializer_slot model w cls.
  Proof.
    intros Hcls. by rewrite /choose_initializer /actual_instance Hcls bool_decide_true.
  Qed.

  Lemma foreign_instance cls obj args w :
    actual w obj ≠ cls -> subtype types w (actual w obj) cls = false ->
    effect_at (finish_creation cls args obj) w (Returned obj) w.
  Proof.
    intros Hother Hforeign out after.
    by rewrite /finish_creation /choose_initializer /actual_instance bool_decide_false // Hforeign.
  Qed.

  Lemma initialization_returned slot obj args w x after :
    initialize_or_drop slot obj args w (Returned x) after <->
      x = obj /\ init slot obj args w (Returned tt) after.
  Proof.
    split.
    - intros ([[]|e] & mid & Hinit & He & Hafter); last discriminate.
      injection He as ->. by subst mid.
    - intros [-> Hinit]. by exists (Returned tt), after.
  Qed.

  Lemma initialization_failed slot obj args w e after :
    initialize_or_drop slot obj args w (Raised e) after <->
      exists mid, init slot obj args w (Raised e) mid /\ drop obj (Some e) mid after.
  Proof.
    split.
    - intros ([[]|err] & mid & Hinit & He & Hdrop); first discriminate.
      injection He as <-. by exists mid.
    - intros (mid & Hinit & Hdrop). by exists (Raised e), mid.
  Qed.

  Lemma type_call_at cls args w new obj mid out after :
    creation_choice cls args w = Construct new ->
    effect_at (create new cls args) w (Returned obj) mid ->
    type_call cls args w out after <-> finish_creation cls args obj mid out after.
  Proof.
    intros Hroute Hnew. rewrite /type_call Hroute /creation_step.
    by apply chain_at.
  Qed.

  Lemma creator_error cls args w new e mid :
    creation_choice cls args w = Construct new ->
    effect_at (create new cls args) w (Raised e) mid ->
    effect_at (type_call cls args) w (Raised e) mid.
  Proof.
    intros Hroute Hnew out after. rewrite /type_call Hroute /creation_step.
    by apply chain_error_at.
  Qed.

  Lemma no_initializer cls args w new obj mid :
    creation_choice cls args w = Construct new ->
    effect_at (create new cls args) w (Returned obj) mid ->
    choose_initializer cls obj mid = None ->
    effect_at (type_call cls args) w (Returned obj) mid.
  Proof.
    intros Hroute Hnew Hnone out after.
    by rewrite (type_call_at _ _ _ _ _ _ _ _ Hroute Hnew) /finish_creation Hnone.
  Qed.

  Lemma initialized cls args w new obj mid slot final :
    creation_choice cls args w = Construct new ->
    effect_at (create new cls args) w (Returned obj) mid ->
    choose_initializer cls obj mid = Some slot ->
    effect_at (init slot obj args) mid (Returned tt) final ->
    effect_at (type_call cls args) w (Returned obj) final.
  Proof.
    intros Hroute Hnew Hslot Hinit out after.
    rewrite (type_call_at _ _ _ _ _ _ _ _ Hroute Hnew) /finish_creation Hslot.
    split.
    - intros (status & last & Hrun & Hrest). by apply Hinit in Hrun as [-> ->].
    - intros [-> ->]. exists (Returned tt), final. split; last done. by apply Hinit.
  Qed.

  Lemma initialization_error cls args w new obj mid slot e last final :
    creation_choice cls args w = Construct new ->
    effect_at (create new cls args) w (Returned obj) mid ->
    choose_initializer cls obj mid = Some slot ->
    effect_at (init slot obj args) mid (Raised e) last ->
    (forall after, drop obj (Some e) last after <-> after = final) ->
    effect_at (type_call cls args) w (Raised e) final.
  Proof.
    intros Hroute Hnew Hslot Hinit Hdrop out after.
    rewrite (type_call_at _ _ _ _ _ _ _ _ Hroute Hnew) /finish_creation Hslot.
    split.
    - intros (status & first & Hrun & Hrest). apply Hinit in Hrun as [-> ->].
      by rewrite Hdrop in Hrest.
    - intros [-> ->]. exists (Raised e), last. split; [by apply Hinit|]. by rewrite Hdrop.
  Qed.
End Creation.
