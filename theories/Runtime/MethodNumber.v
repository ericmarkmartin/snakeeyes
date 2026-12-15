From Stdlib Require Import ZArith Lia String ssreflect.
From stdpp Require Import gmap list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Dispatch Number
  Integral Methods MethodArithmetic.
Require SnakeEyes.Runtime.Metadata.

Definition unary_name op := Metadata.ascii (match op with
  | Positive => "__pos__" | Negative => "__neg__"
  | Absolute => "__abs__" | Invert => "__invert__" end)%string.

Definition keep_input op n :=
  match op with Positive => true | Absolute => (0 <=? n)%Z | _ => false end.

Lemma kept_value op n : keep_input op n = true -> integer_unary op n = n.
Proof.
  destruct op; simpl; try discriminate; first done.
  intros Hn. by apply Z.abs_eq, Z.leb_le.
Qed.

Section Integers.
  Context {W O E : Type}.
  Variable model : integral_model W O E.

  (* Exact integer unary plus and nonnegative abs can retain the same
     object. Strict subclasses go through the exact integer builder. *)
  Definition integer_action op x w out after :=
    exists n, integer_payload model w x = Some n /\
      ((exact_integer model w x /\ keep_input op n = true /\ succeed x w out after) \/
       ((~ exact_integer model w x \/ keep_input op n = false) /\
         construct model MakeInt (integer_unary op n) w out after)).

  Lemma retained_integer op x w n :
    integer_payload model w x = Some n -> exact_integer model w x ->
    keep_input op n = true -> effect_at (integer_action op x) w (Returned x) w.
  Proof.
    intros Hn Hexact Hkeep out after. split.
    - intros (k & Hk & Hcase). assert (k=n) by congruence. subst k.
      destruct Hcase as [(_ & _ & Hstep)|[[Hbad|Hbad] _]]; [done|contradiction|congruence].
    - intros Hout. exists n. split; first done. left. done.
  Qed.

  Lemma built_integer op x w n out after :
    integer_payload model w x = Some n ->
    (~exact_integer model w x \/ keep_input op n = false) ->
    integer_action op x w out after <->
      construct model MakeInt (integer_unary op n) w out after.
  Proof.
    intros Hn Hbuild. split.
    - intros (k & Hk & Hcase). assert (k=n) by congruence. subst k.
      destruct Hcase as [(Hexact & Hkeep & _)|[_ Hstep]]; last done.
      destruct Hbuild; [contradiction|congruence].
    - intros Hout. exists n. split; first done. by right.
  Qed.

  Lemma integer_answer op x w n y after :
    integer_payload model w x = Some n -> integer_action op x w (Returned y) after ->
    exact_integer model after y /\ integer_payload model after y = Some (integer_unary op n).
  Proof.
    intros Hn (k & Hk & Hcase). assert (k=n) by congruence. subst k.
    destruct Hcase as [(Hexact & Hkeep & Hout)|[_ [_ Hresult]]]; last done.
    destruct Hout as [Heq ->]. injection Heq as ->. by rewrite (kept_value _ _ Hkeep).
  Qed.
End Integers.

Inductive unary_slot (S : Type) := PythonNumber | IntegerNumber | BooleanInvert | NativeNumber (native : S).
Arguments PythonNumber {S}.
Arguments IntegerNumber {S}.
Arguments BooleanInvert {S}.
Arguments NativeNumber {S} _.

Record unary_profile (W Id Slot S E : Type) `{Countable Id} := {
  unary_methods : method_model W Id Slot E;
  integers : integral_model W Id E;
  numeric_slot : unary_number -> W -> Id -> option (unary_slot S);
  unsupported : unary_number -> Id -> W -> E -> W -> Prop;
  absent_method : unary_number -> Id -> W -> E -> W -> Prop;
  warn_invert : effect W unit E;
  native_number : unary_number -> S -> Id -> effect W Id E
}.
Arguments unary_profile _ _ _ _ _ {_ _}.
Arguments unary_methods {W Id Slot S E _ _} _.
Arguments integers {W Id Slot S E _ _} _.
Arguments numeric_slot {W Id Slot S E _ _} _.
Arguments unsupported {W Id Slot S E _ _} _.
Arguments absent_method {W Id Slot S E _ _} _.
Arguments warn_invert {W Id Slot S E _ _} _.
Arguments native_number {W Id Slot S E _ _} _.

Section Unary.
  Context {W Slot S E : Type} `{Countable Id}.
  Variable profile : unary_profile W Id Slot S E.
  Local Notation m := (unary_methods profile).
  Local Notation ints := (integers profile).

  Definition python_number op x :=
    invoke_or m (unary_name op) (λ y, reject (absent_method profile op y)) x [].

  Definition invert_boolean x := chain (warn_invert profile) (λ _, integer_action ints Invert x).

  Definition number_lookup op w x :=
    option_map (λ slot, (op,slot)) (numeric_slot profile op w x).

  Definition number_handler (choice : unary_number * unary_slot S) x : effect W Id E :=
    match choice.2 with
    | PythonNumber => python_number choice.1 x
    | IntegerNumber => integer_action ints choice.1 x
    | BooleanInvert => invert_boolean x
    | NativeNumber s => native_number profile choice.1 s x
    end.

  Definition number_call op := slot_call (number_lookup op) (unsupported profile op) number_handler.

  Lemma number_slot op x w slot out after :
    numeric_slot profile op w x = Some slot ->
    number_call op x w out after <-> number_handler (op,slot) x w out after.
  Proof.
    intros Hslot. assert (Hchoice : number_lookup op w x = Some (op,slot)) by
      (rewrite /number_lookup Hslot; done).
    split; [intros Hcall; exact (known_slot Hchoice Hcall)|].
    intros Hcall. eapply Dispatch; [exact Hchoice|done].
  Qed.

  Lemma exact_retained op x w n :
    numeric_slot profile op w x = Some IntegerNumber ->
    integer_payload ints w x = Some n -> exact_integer ints w x -> keep_input op n = true ->
    effect_at (number_call op x) w (Returned x) w.
  Proof.
    intros Hslot Hn Hexact Hkeep out after. rewrite (number_slot _ _ _ _ _ _ Hslot).
    apply (retained_integer ints op x w n); done.
  Qed.

  Lemma warning_error x w e after :
    numeric_slot profile Invert w x = Some BooleanInvert ->
    effect_at (warn_invert profile) w (Raised e) after ->
    effect_at (number_call Invert x) w (Raised e) after.
  Proof.
    intros Hslot Hwarn out last. rewrite (number_slot _ _ _ _ _ _ Hslot).
    by apply (chain_error_at (warn_invert profile) (λ _, integer_action ints Invert x)).
  Qed.

  Lemma warned_integer x w n mid y after :
    numeric_slot profile Invert w x = Some BooleanInvert ->
    effect_at (warn_invert profile) w (Returned tt) mid ->
    integer_payload ints mid x = Some n ->
    number_call Invert x w (Returned y) after ->
    exact_integer ints after y /\ integer_payload ints after y = Some (Z.lnot n).
  Proof.
    intros Hslot Hwarning Hn. rewrite (number_slot _ _ _ _ _ _ Hslot).
    intros Hcall. apply (integer_answer ints Invert x mid n y after Hn).
    by apply (chain_at (warn_invert profile) (λ _, integer_action ints Invert x)
      tt w mid Hwarning (Returned y) after).
  Qed.

  (* Unary slots return arbitrary objects, including NotImplemented.
     Their target is released on both exits. *)
  Lemma callback_at op x w d t first answer mid after :
    numeric_slot profile op w x = Some PythonNumber ->
    find_special (method_attrs m) (unary_name op) w x = Some d ->
    effect_at (prepare_target m d x) w (Returned t) first ->
    effect_at (invoke_target m [] t) first answer mid ->
    (forall last, drop_target m t (pending answer) mid last <-> last = after) ->
    effect_at (number_call op x) w answer after.
  Proof.
    intros Hslot Hlookup Hprepare Hcall Hdrop out final.
    rewrite (number_slot _ _ _ _ _ _ Hslot) /number_handler /= /python_number /invoke_or Hlookup.
    apply (chain_success_at _ _ t _ first); first done.
    apply (cleanup_at _ _ _ _ _ mid); done.
  Qed.

  Lemma binding_error op x w d e after :
    numeric_slot profile op w x = Some PythonNumber ->
    find_special (method_attrs m) (unary_name op) w x = Some d ->
    effect_at (prepare_target m d x) w (Raised e) after ->
    effect_at (number_call op x) w (Raised e) after.
  Proof.
    intros Hslot Hlookup Hprepare out final.
    rewrite (number_slot _ _ _ _ _ _ Hslot) /number_handler /= /python_number /invoke_or Hlookup.
    by apply chain_error_at.
  Qed.

  Variable release : Id -> option E -> W -> W -> Prop.

  Definition negate_positive x :=
    chain (number_call Positive x) (λ y, cleanup release y (number_call Negative y)).

  Lemma negate_positive_at x w y first answer mid after :
    effect_at (number_call Positive x) w (Returned y) first ->
    effect_at (number_call Negative y) first answer mid ->
    (forall last, release y (pending answer) mid last <-> last = after) ->
    effect_at (negate_positive x) w answer after.
  Proof.
    intros Hpos Hneg Hrelease.
    apply (chain_success_at _ _ y _ first); first done.
    apply (cleanup_at _ _ _ _ _ mid); done.
  Qed.

  Lemma integer_negate_positive x w n out after :
    numeric_slot profile Positive w x = Some IntegerNumber ->
    numeric_slot profile Negative w x = Some IntegerNumber ->
    integer_payload ints w x = Some n -> exact_integer ints w x ->
    negate_positive x w out after <->
    cleanup release x (construct ints MakeInt (-n)%Z) w out after.
  Proof.
    intros Hpos Hneg Hpayload Hexact.
    rewrite /negate_positive
      (chain_at _ _ x w w (exact_retained Positive x w n Hpos Hpayload Hexact eq_refl))
      /cleanup. split.
    - intros (mid & Hcall & Hdrop). exists mid. split; last done.
      apply (proj1 (built_integer ints Negative x w n out mid Hpayload (or_intror eq_refl))).
      by apply (proj1 (number_slot Negative x w _ out mid Hneg)).
    - intros (mid & Hcall & Hdrop). exists mid. split; last done.
      apply (proj2 (number_slot Negative x w _ out mid Hneg)).
      by apply (proj2 (built_integer ints Negative x w n out mid Hpayload (or_intror eq_refl))).
  Qed.
End Unary.
