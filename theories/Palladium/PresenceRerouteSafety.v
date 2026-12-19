From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionFrame ExpressionOwnership ExpressionGraph ExpressionTyping
  ExpressionSafety ServiceSite ServiceResume CallAgreement HasattrGuard GetterHeap PresenceGraph
  PresenceProgram PresenceRoots PresenceTyping PresenceSafety PresenceResume PresenceFailure
  PresenceFaultRoots PresenceFaultSafety PresenceReroute.

Module NameSafety.
  Import Watched WatchCall FailedRead NameSlot.
  Local Notation inputs := (PresenceResume.inputs true).
  Local Notation caller := (PresenceResume.caller true).
  Local Notation mid := (FailedRead.changed).
  Local Notation suffix := (PresenceResume.suffix).
  Definition stack := [ObjectValue 14;ObjectValue 2;ObjectValue 3;ObjectValue 22].
  Definition held := active_roots table inputs stack.

  (* The old class entry 14 is now doubly rooted by the caller,
     through the name argument and active operand. Its equal-text
     literal 6 remains independently rooted by the code object. *)
  Lemma aliases : held = [14;2;3;22;6;3;2;14;22;8].
  Proof. done. Qed.

  Lemma operands why :
    ServiceSite.before (fast why) table inputs prefix [] initial stack initial.
  Proof.
    exists (Returned (ObjectValue 22)), initial. split; first done.
    exists (Returned (ObjectValue 3)), initial. split; first done.
    exists (Returned (ObjectValue 2)), initial. split; first done.
    by exists (Returned (ObjectValue 14)), initial.
  Qed.

  Lemma called why :
    instruction_effect (fast why) table inputs (InvokeObject 2) stack initial (answer why) mid.
  Proof.
    exact (proj2 (lift_value_at ObjectValue _ _ _ _ (test_at why) (answer why) mid)
      (conj eq_refl eq_refl)).
  Qed.

  Section Typing.
    Context `{!objectsG Σ nat}.
    Variable γ : object_names.
    Local Notation policy := (tracing_policy heap reserve retirement γ).
    Local Notation frame := (protected_frame γ heap policy).
    Local Notation typed why := (expression_typed (fast why) table inputs γ heap policy (post why)).

    Theorem checked why : typed why [] code initial.
    Proof.
      apply (call_typed_iff (api why) _ (Hasattr.same_call _ _ _ _ _ (evidence why))).
      eapply type_local with (v := ObjectValue 22); first done.
      eapply type_local with (v := ObjectValue 3); first done.
      eapply type_local with (v := ObjectValue 2); first done.
      eapply type_local with (v := ObjectValue 14); first done.
      eapply (FaultSafety.checked_call γ why (api why) 14 (test_at why));
        intros ->; [exact (later MissingField)|done|done].
    Qed.

    Definition ready why := typed why stack (InvokeObject 2 :: suffix) initial.

    Lemma prepare why :
      frame caller initial None ==∗ frame held initial None ∗ ⌜ready why⌝.
    Proof.
      exact (ServiceSite.enter _ _ _ _ _ _ _ prefix (InvokeObject 2 :: suffix)
        [] initial stack initial (checked why) (operands why)).
    Qed.

    Lemma finish why :
      ready why ->
      frame (FaultRoots.exported why ++ held) mid (pending (answer why)) ==∗
      frame (FaultRoots.exported why ++ caller) (final why) (pending (result why)) ∗
      ⌜frame_execution body (api why) arguments initial (result why) (final why)⌝.
    Proof.
      iIntros (Hready) "H".
      iMod (ServiceResume.exact_frame body (fast why) arguments γ heap policy
        prefix (InvokeObject 2) suffix initial stack initial (answer why) mid (result why) (final why)
        lowered (operands why) Hready (called why) with "H") as "[$ %Hrun]".
      iModIntro. iPureIntro. by apply guarded.
    Qed.
  End Typing.

  Local Definition resources : gFunctors :=
    #[invΣ; objectsΣ nat; ghost_varΣ (machine_state world nat)].

  Theorem safe why :
    adequate (Λ:=expression_machine (fast why) table inputs) NotStuck
      (Evaluating [] code) (initial,None) (expression_exit table heap (post why) inputs).
  Proof.
    apply (expression_safe _ _ _ _ resources).
    iMod (tracing_start heap reserve retirement caller initial
      (closed initial) (watched_roots CheckPresence true) with "[]") as (γ) "H".
    { by iIntros (γ) "_". }
    iModIntro. iExists γ, (tracing_policy heap reserve retirement γ). iFrame.
    iPureIntro. apply checked.
  Qed.
End NameSafety.
