From Stdlib Require Import ZArith ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects Operators OperatorSlots OperatorPhase
  Methods MethodComparison MethodOverload MethodArithmetic.

Section Installed.
  Context `{Countable Id} {W Slot S E : Type}.
  Variable methods : method_model W Id Slot E.
  Variable base : arithmetic_slots W Id S E.
  Variable powers : power_slots W Id S E.
  (* None identifies a native handler. A selected slot can still run
     after a previous callback has removed it from the current type. *)
  Variable wrapper : S -> option mode.

  Definition ordinary_code method w x :=
    match method with
    | Arithmetic op => ordinary_handler base (Binary op Ordinary) w x
    | DivmodMethod => ordinary_handler base Divmod w x
    | PowerMethod => power_handler powers w x
    end.

  Definition installed_shared method w x :=
    match ordinary_code method w x with
    | Some s => match wrapper s with Some Ordinary => true | _ => false end
    | None => false
    end.

  Definition installed_protocol checks results missing : numeric_protocol W Id E := {|
    slot_types := graph_types (method_attrs methods);
    uses_shared_slot := installed_shared;
    overloads := checks;
    numeric_results := results;
    missing_numeric := missing
  |}.

  Lemma installed_ordinary request w x :
    ordinary_code (requested_method request) w x =
    ordinary_handler base (ordinary_request request) w x.
  Proof. by destruct request. Qed.
End Installed.

Section Slots.
  Context `{Countable Id} {W Slot S E : Type} `{EqDecision S}.
  Variable methods : method_model W Id Slot E.
  Variable protocol : numeric_protocol W Id E.
  Variable wrapper : S -> option mode.
  Variable base : arithmetic_slots W Id S E.

  Definition binary_method_slot request x y s :=
    match wrapper s with
    | Some Ordinary => arithmetic_attempt methods protocol (requested_method request) x y
    | Some InPlace =>
        match request with
        | Binary op InPlace => inplace_attempt methods protocol (Arithmetic op) x y
        | _ => call_numeric base request x y s
        end
    | None => call_numeric base request x y s
    end.

  Definition method_tables : arithmetic_slots W Id S E := {|
    numeric_types := slot_types protocol;
    ordinary_handler := ordinary_handler base;
    inplace_handler := inplace_handler base;
    call_numeric := binary_method_slot;
    sequence_table := sequence_table base;
    call_concat := call_concat base;
    repeat_count := repeat_count base;
    call_repeat := call_repeat base;
    binary_error := binary_error base
  |}.

  Definition method_operators := slot_operators method_tables.

  (* The outer dispatcher tries the common slot once. The shared
     handler itself decides whether to run the reflected method. *)
  Lemma shared_ordinary request x y w s out after :
    ordinary_handler base (ordinary_request request) w x = Some s ->
    ordinary_handler base (ordinary_request request) w y = Some s ->
    wrapper s = Some Ordinary ->
    ordinary_call method_operators request x y w out after <->
    or_else (arithmetic_attempt methods protocol (requested_method request) x y)
      (fallback_call method_operators request x y) w out after.
  Proof.
    intros Hx Hy Hwrapper.
    have Hpair : priority (binary_slots method_operators request x y w) = [s].
    { by rewrite /= /operator_pair /= Hx Hy shared_handler. }
    rewrite /ordinary_call Hpair phase_step.
    have Hslot : invoke_binary method_operators request x y s =
        arithmetic_attempt methods protocol (requested_method request) x y
      by rewrite /= /binary_method_slot Hwrapper.
    rewrite Hslot /or_else. split;
      intros [Hvalue|[Herror|(mid & Hdecline & Hnext)]];
      [by left|by right; left| |by left|by right; left|];
      right; right; exists mid.
    - split; first done. by apply phase_empty in Hnext.
    - split; first done. by apply phase_empty.
  Qed.

  Variable powers : power_slots W Id S E.
  Variable none : Id.
  Local Notation results := (numeric_results protocol).

  (* In 3.13 a real modulus disables __rpow__. The in-place wrapper
     calls __ipow__ with the exponent alone, even with a modulus. *)
  Definition full_power x y z : effect W (option Id) E :=
    λ w, if uses_shared_slot protocol PowerMethod w x then
      chain (required_numeric methods protocol (numeric_name PowerMethod ForwardMethod) x [y;z])
        (inspect_result results) w
      else consume_decline results w.

  Definition method_power_slot x y z s :=
    match wrapper s with
    | Some Ordinary => if bool_decide (z = none)
        then arithmetic_attempt methods protocol PowerMethod x y
        else full_power x y z
    | Some InPlace => inplace_attempt methods protocol PowerMethod x y
    | None => call_power powers x y z s
    end.

  Definition method_power_tables : power_slots W Id S E := {|
    power_types := slot_types protocol;
    power_handler := power_handler powers;
    inplace_power_handler := inplace_power_handler powers;
    call_power := method_power_slot;
    power_error := power_error powers
  |}.

  Definition method_powers := slot_power method_power_tables.

  Lemma binary_power_slot x y s :
    wrapper s = Some Ordinary ->
    invoke_power _ _ _ _ method_powers x y none s =
      arithmetic_attempt methods protocol PowerMethod x y.
  Proof. intros Hs. by rewrite /= /method_power_slot Hs bool_decide_true. Qed.

  Lemma left_only_power x y z s w :
    wrapper s = Some Ordinary -> z ≠ none ->
    uses_shared_slot protocol PowerMethod w x = false ->
    invoke_power _ _ _ _ method_powers x y z s w = consume_decline results w.
  Proof.
    intros Hs Hmod Hnative. by rewrite /= /method_power_slot Hs bool_decide_false // /full_power Hnative.
  Qed.

  Lemma inplace_power_ignores_modulus x y z z' s :
    wrapper s = Some InPlace ->
    invoke_power _ _ _ _ method_powers x y z s =
    invoke_power _ _ _ _ method_powers x y z' s.
  Proof. intros Hs. by rewrite /= /method_power_slot Hs. Qed.
End Slots.
