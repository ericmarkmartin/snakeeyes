From Stdlib Require Import ssreflect ZArith.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup Methods TypeCall CallFrame.

(* The Python-defined slot wrappers take the original invocation frame.
   A direct call and a call through a descriptor may use the same frame
   representation and different implicit leading arguments. *)
Record constructor_methods (W O A Slot E : Type) `{Countable O} := ConstructorMethods {
  class_methods : method_model W O Slot E;
  invoke_frame : method_target O -> A -> effect W O E;
  lookup_new : O -> effect W O E;
  missing_call : O -> effect W O E;
  missing_init : O -> effect W O E;
  none_object : O;
  invalid_init : O -> W -> E -> W -> Prop;
  release_value : O -> option E -> W -> W -> Prop
}.
Arguments class_methods {W O A Slot E _ _} _.
Arguments invoke_frame {W O A Slot E _ _} _.
Arguments lookup_new {W O A Slot E _ _} _.
Arguments missing_call {W O A Slot E _ _} _.
Arguments missing_init {W O A Slot E _ _} _.
Arguments none_object {W O A Slot E _ _} _.
Arguments invalid_init {W O A Slot E _ _} _.
Arguments release_value {W O A Slot E _ _} _.

(* __new__ uses ordinary attribute lookup on the class object. The
   metaclass can intercept that lookup. The class is passed explicitly
   even when the resulting callable was already bound by its descriptor. *)
Definition lookup_new_from {W O E} (attrs : lookup_model W O E)
    (name : list Z -> O) cls := get attrs Attribute cls (name new_name).

Section Slots.
  Context `{Countable Id} {W A Slot E : Type}.
  Variable model : constructor_methods W Id A Slot E.
  Local Notation methods := (class_methods model).
  Local Notation invoke := (invoke_frame model).
  Local Notation release := (release_value model).

  Definition python_call := framed_method methods invoke call_name (missing_call model).

  Definition python_new cls args :=
    chain (lookup_new model cls)
      (λ f, cleanup release f (invoke (Target f (Some cls)) args)).

  Definition check_initializer v : effect W unit E :=
    cleanup release v (if bool_decide (v = none_object model)
      then succeed tt else reject (invalid_init model v)).

  Definition init_result := framed_method methods invoke init_name (missing_init model).

  Definition python_init obj args := chain (init_result obj args) check_initializer.

  Lemma creator_intercepted cls args w e after :
    effect_at (lookup_new model cls) w (Raised e) after ->
    effect_at (python_new cls args) w (Raised e) after.
  Proof. apply chain_error_at. Qed.

  Lemma creator_invoked cls args f w found answer called after :
    effect_at (lookup_new model cls) w (Returned f) found ->
    effect_at (invoke (Target f (Some cls)) args) found answer called ->
    (∀ last, release f (pending answer) called last <-> last = after) ->
    effect_at (python_new cls args) w answer after.
  Proof. intros Hread Hcall Hdrop. eapply chain_success_at; first exact Hread.
    by eapply cleanup_at. Qed.

  Lemma initializer_raised obj args w e after :
    effect_at (init_result obj args) w (Raised e) after ->
    effect_at (python_init obj args) w (Raised e) after.
  Proof. apply chain_error_at. Qed.

  Lemma initializer_returned_none obj args w mid after :
    effect_at (init_result obj args) w (Returned (none_object model)) mid ->
    (∀ last, release (none_object model) None mid last <-> last = after) ->
    effect_at (python_init obj args) w (Returned tt) after.
  Proof.
    intros Hcall Hdrop. eapply chain_success_at; first exact Hcall.
    rewrite /check_initializer bool_decide_true //. eapply cleanup_at; last exact Hdrop. done.
  Qed.

  (* A bad result installs the error before the temporary is released.
     type_call will then discard the instance with that error pending. *)
  Lemma initializer_returned_value obj args w v mid e failed after :
    v ≠ none_object model ->
    effect_at (init_result obj args) w (Returned v) mid ->
    (∀ err last, invalid_init model v mid err last <-> err = e /\ last = failed) ->
    (∀ last, release v (Some e) failed last <-> last = after) ->
    effect_at (python_init obj args) w (Raised e) after.
  Proof.
    intros Hbad Hcall Herror Hdrop. eapply chain_success_at; first exact Hcall.
    rewrite /check_initializer bool_decide_false //. eapply cleanup_at; last exact Hdrop.
    intros out last. split.
    - intros (err & -> & Hfailed). apply Herror in Hfailed as [-> ->]. done.
    - intros [-> ->]. exists e. split; last by apply Herror. done.
  Qed.

  Context {N I : Type}.
  Variable base : constructor_model W Id A N I E.
  Variable use_new : N -> bool.
  Variable use_init : I -> bool.

  (* Keep the runtime's slot selection and all native implementations.
     The two choices are independent, including for inherited slots. *)
  Definition install_methods : constructor_model W Id A N I E := {|
    constructor_types := constructor_types base;
    builtin_type := builtin_type base;
    argument_form := argument_form base;
    creator_slot := creator_slot base;
    invoke_creator := λ n, if use_new n then python_new else invoke_creator base n;
    initializer_slot := initializer_slot base;
    invoke_initializer := λ i, if use_init i then python_init else invoke_initializer base i;
    creation_fault := creation_fault base;
    release_created := release_created base
  |}.

  Lemma slot_choices cls a obj :
    creation_choice install_methods cls a = creation_choice base cls a /\
    choose_initializer install_methods cls obj = choose_initializer base cls obj.
  Proof. done. Qed.
End Slots.
