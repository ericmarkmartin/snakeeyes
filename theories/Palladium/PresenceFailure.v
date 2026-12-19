From Stdlib Require Import ZArith PeanoNat ssreflect.
From stdpp Require Import list.
From SnakeEyes.Runtime Require Import Objects Attributes Result Effects EffectTrace Interop
  Lookup FilteredLookup OptionalStatus BuiltinHasattr.
From SnakeEyes.Palladium Require Import Expression ExpressionEffects ExpressionFrame CallAgreement
  HasattrGuard GetterHeap DescriptorPlan TailService PresenceGraph PresenceLookup PresenceProgram.

(* The data descriptor mutates its class and then raises. Its caller
   keeps an independent argument reference to the old descriptor.
   Both branches return a null optional pointer. Only the matching
   exception is cleared before the later operands run. *)
Module FailedRead.
  Import Watched WatchCall.
  Local Open Scope nat_scope.
  Inductive fault := MissingField | OtherFailure.
  Definition error why := match why with MissingField => 15 | OtherFailure => 7 end.
  Definition getter why : positional world nat nat := λ f xs w r t,
    f = 4 ∧ xs = [14;2;1] ∧ stage w = Attached ∧
    r = Raised (error why) ∧ t = advance Detached w.
  Definition attributes why := descriptor_runtime FieldTest.routes 7 15 (getter why).
  Definition read why := generic_get (attributes why).
  Definition changed := Snapshot Detached [].

  Lemma before why :
    effect_at (read why 2 6) initial (Raised (error why)) changed.
  Proof.
    intros r t. rewrite /read /attributes -descriptor_action.
    change ((4 = 4 ∧ [14;2;1] = [14;2;1] ∧ Attached = Attached ∧
      r = Raised (error why) ∧ t = changed) <-> r = Raised (error why) ∧ t = changed).
    naive_solver.
  Qed.

  Lemma later why :
    effect_at (read why 2 6) changed (Returned 13) changed.
  Proof. intros r t. by rewrite /read /attributes -descriptor_action. Qed.

  Definition model why : lookup_model world nat nat := {|
    get := λ kind, match kind with Attribute => read why | Item => λ _ _ _ _ _, False end;
    direct_lookup := λ _ _ _, None;
    is_missing := is_missing (FieldTest.model true);
    clear_missing := clear_missing (FieldTest.model true);
    discard_value := discard_value (FieldTest.model true);
    report := report (FieldTest.model true)
  |}.

  Definition raw why : api_result (option nat) nat :=
    match why with MissingField => Returned None | OtherFailure => Raised 7 end.
  Definition result why := BuiltinPresence.boxed constants (presence_result (raw why)).
  Definition final why := match why with
    | MissingField => observe 13 changed
    | OtherFailure => changed
    end.
  Definition answer why := tagged_exit ObjectValue (result why).
  Definition post why r w := r = answer why ∧ w = final why.

  Lemma optional why :
    effect_at (optional_lookup (model why) Attribute 2 6) initial (raw why) changed.
  Proof.
    destruct why.
    - eapply optional_slot_missing; [done|exact (before MissingField)|done|done].
    - eapply optional_slot_error; [done|exact (before OtherFailure)|done].
  Qed.

  Definition invoke why : positional world nat nat := λ f,
    if Nat.eqb f 3 then BuiltinPresence.positional constants (model why) invalid
    else WatchCall.invoke true f.
  Definition api why :=
    ExpressionRuntime (λ _, impossible_effect) (read why) (invoke why)
      100%Z (λ _, impossible_effect) (λ _, impossible_effect).
  Definition fast why :=
    Hasattr.specialize strings is_check (api why) constants (model why).

  Lemma evidence why :
    Hasattr.evidence strings is_check (api why) constants (model why).
  Proof. intros w f x n Hf. apply Nat.eqb_eq in Hf. by subst f. Qed.

  Lemma test_at why :
    effect_at (invoke why 3 [2;6]) initial (result why) changed.
  Proof.
    apply (BuiltinPresence.read_at constants (model why) 2 6 initial (presence_result (raw why))).
    eapply BuiltinPresence.checked_at; first exact (optional why).
    by destruct why.
  Qed.

  Lemma guarded why w r t :
    frame_execution body (fast why) (args CheckPresence true) w r t <->
    frame_execution body (api why) (args CheckPresence true) w r t.
  Proof.
    exact (call_frame_iff (api why) _ (Hasattr.same_call _ _ _ _ _ (evidence why))
      body (args CheckPresence true) w r t).
  Qed.

  Example different_exits :
    result MissingField = Returned 27 ∧ visited (final MissingField) = [13] ∧
    result OtherFailure = Raised 7 ∧ visited (final OtherFailure) = [] ∧
    stage (final MissingField) = Detached ∧ stage (final OtherFailure) = Detached.
  Proof. done. Qed.
End FailedRead.
