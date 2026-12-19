From Stdlib Require Import PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Text Attributes Lookup
  BuiltinGetattr.
From SnakeEyes.Palladium Require Import Expression FrameSteps GetattrGuard GetattrOptional
  GetattrModel GetattrDefault SavedGlobalModel SavedGlobalProgram.

(* A countermodel to choosing the optional route before evaluating
   the default. A slot miss creates a pending error whose cleanup
   rebinds the global. A direct miss has no pending error to clear.
   Both routes produce the same result identity. *)
Module ProbeSite.
  Import AttrSite AttrDefault.
  Definition slots : lookup_model binding_state nat nat := {|
    get := checked_get;
    direct_lookup := λ _ _ _, None;
    is_missing := is_missing model;
    clear_missing := λ _ _ t, t = PickInstalled;
    discard_value := discard_value model;
    report := report model
  |}.

  (* An optimized probe is available only for receiver 2 after
     evaluating make_default(). Its field "target" is absent. *)
  Definition probe n :=
    if Nat.eqb n 12 then λ out t, out = Returned None ∧ t = EchoInstalled
    else via_slot slots Attribute 2 n EchoInstalled.

  Definition operations (enabled : bool) : lookup_model binding_state nat nat := {|
    get := get slots;
    direct_lookup := λ kind w x,
      match kind,w with
      | Attribute,EchoInstalled => if enabled && Nat.eqb x 2 then Some probe else None
      | _,_ => None
      end;
    is_missing := is_missing slots;
    clear_missing := clear_missing slots;
    discard_value := discard_value slots;
    report := report slots
  |}.

  Definition runtime enabled valid :=
    replace_calls binding_api (λ f xs,
      if Nat.eqb f 5 then builtin_getattr (operations enabled) type_error xs else invoke valid f xs).
  Definition checked enabled valid :=
    OptionalAttr.specialize binding_strings known (runtime enabled valid) (operations enabled).

  Lemma evidence enabled valid :
    Getattr.evidence binding_strings known (runtime enabled valid) (operations enabled) type_error.
  Proof.
    constructor.
    - intros w f H. apply Nat.eqb_eq in H. by subst f.
    - exact (Getattr.text_lookup _ _ _ _ _ (identifies valid)).
  Qed.

  Lemma invokes enabled valid x n d w r t :
    call_object (checked enabled valid) 5 [x;n;d] w r t <->
    with_default (operations enabled) x n d w r t.
  Proof.
    exact (OptionalAttr.same_call _ _ _ _ _ (evidence enabled valid) 5 [x;n;d] w r t).
  Qed.

  Lemma after_default valid d :
    effect_at (call_object (checked true valid) 5 [2;12;d]) EchoInstalled
      (Returned d) EchoInstalled.
  Proof.
    intros r t. change ((∃ reply : api_result (option nat) nat,
      (reply = Returned None ∧ t = EchoInstalled) ∧ r = OptionalAttr.unpack d reply) <->
      r = Returned d ∧ t = EchoInstalled).
    split; first by intros (q & [-> H] & ->).
    intros [-> ->]. by exists (Returned None).
  Qed.

  Lemma through_slot valid d :
    effect_at (call_object (checked false valid) 5 [2;12;d]) EchoInstalled
      (Returned d) PickInstalled.
  Proof.
    intros r t. rewrite invokes.
    exact (missing_default (operations false) 2 12 d EchoInstalled 7 EchoInstalled PickInstalled eq_refl (absent_at EchoInstalled) eq_refl
      (λ _, iff_refl _) r t).
  Qed.

  Example initially_equal valid d :
    call_object (checked false valid) 5 [2;12;d] PickInstalled =
    call_object (checked true valid) 5 [2;12;d] PickInstalled.
  Proof. done. Qed.

  Example invocation_disagrees valid d :
    call_object (checked true valid) 5 [2;12;d] EchoInstalled (Returned d) EchoInstalled ∧
    ¬ call_object (checked false valid) 5 [2;12;d] EchoInstalled (Returned d) EchoInstalled.
  Proof. rewrite after_default through_slot. naive_solver. Qed.
End ProbeSite.
