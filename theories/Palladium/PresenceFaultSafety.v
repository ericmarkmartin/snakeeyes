From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Language Expression ExpressionEval ExpressionEffects
  ExpressionMachine ExpressionFrame ExpressionOwnership ExpressionGraph ExpressionTyping
  ExpressionSafety ServiceSite ServiceResume CallAgreement HasattrGuard GetterHeap PresenceGraph
  PresenceProgram PresenceRoots PresenceTyping PresenceSafety PresenceResume PresenceFailure
  PresenceFaultRoots.

Module FaultSafety.
  Import Watched WatchCall FailedRead.
  Local Notation inputs := (PresenceResume.inputs true).
  Local Notation caller := (PresenceResume.caller true).
  Local Notation mid := (FailedRead.changed).
  Local Notation stack := (PresenceResume.stack).
  Local Notation prefix := (PresenceResume.prefix).
  Local Notation suffix := (PresenceResume.suffix).
  Local Notation lift proof := (lift_value_at ObjectValue _ _ _ _ proof).

  Lemma operands why :
    ServiceSite.before (fast why) table inputs prefix [] initial stack initial.
  Proof.
    exists (Returned (ObjectValue 22)), initial. split; first done.
    exists (Returned (ObjectValue 3)), initial. split; first done.
    exists (Returned (ObjectValue 2)), initial. split; first done.
    by exists (Returned (ObjectValue 6)), initial.
  Qed.

  Lemma called why :
    instruction_effect (fast why) table inputs (InvokeObject 2) stack initial (answer why) mid.
  Proof.
    exact (proj2 (lift (test_at why) (answer why) mid) (conj eq_refl eq_refl)).
  Qed.

  Section Typing.
    Context `{!objectsG Σ nat}.
    Variable γ : object_names.
    Local Notation policy := (tracing_policy heap reserve retirement γ).
    Local Notation frame := (protected_frame γ heap policy).
    Local Notation typed why :=
      (expression_typed (fast why) table inputs γ heap policy (post why)).

    (* The same continuation applies after a descriptor or an ordinary
       tp_getattro slot changed the class and raised. On an unmatched
       error no evidence about the later field or calls is needed. *)
    Lemma checked_call why (services : expression_runtime world nat) name :
      effect_at (call_object services 3 [2;name]) initial (result why) mid ->
      (why = MissingField -> effect_at (lookup_field services 2 6) mid (Returned 13) mid) ->
      (why = MissingField -> effect_at (call_object services 8 [13])
        mid (Returned 13) (final why)) ->
      (why = MissingField -> effect_at (call_object services 22 [27;13])
        (final why) (Returned 27) (final why)) ->
      expression_typed services table inputs γ heap policy (post why)
        [ObjectValue name; ObjectValue 2; ObjectValue 3; ObjectValue 22]
        (InvokeObject 2 :: suffix) initial.
    Proof.
      intros Htest Hlater Hvisit Hfirst.
      eapply type_known; [apply (FaultRoots.support_at _ _ why _ Htest)|exact (lift Htest)|].
      destruct why; last done.
      eapply type_local with (v := ObjectValue 8); first done.
      eapply type_local with (v := ObjectValue 2); first done.
      eapply type_name with (x := 6) (key := read_key); first done.
      have Hx := lift (Hlater eq_refl).
      have Hlive : live (heap mid) 13 := current_live Detached [].
      eapply type_known; [|exact Hx|].
      { eapply same_graph; [exact Hx|done|done]. }
      have Hv := lift (Hvisit eq_refl).
      eapply type_known; [|exact Hv|].
      { eapply same_graph; [exact Hv|done|exact Hlive]. }
      have Hf := lift (Hfirst eq_refl).
      eapply type_known; [|exact Hf|by constructor].
      eapply same_graph; [exact Hf|done|apply (booleans _ false)].
    Qed.

    Theorem checked why : typed why [] code initial.
    Proof.
      apply (call_typed_iff (api why) _ (Hasattr.same_call _ _ _ _ _ (evidence why))).
      eapply type_local with (v := ObjectValue 22); first done.
      eapply type_local with (v := ObjectValue 3); first done.
      eapply type_local with (v := ObjectValue 2); first done.
      eapply type_name with (x := 6) (key := read_key); first done.
      eapply (checked_call why (api why) 6 (test_at why));
        intros ->; [exact (later MissingField)|done|done].
    Qed.

    Definition ready why := typed why stack (InvokeObject 2 :: suffix) initial.

    Lemma prepare why :
      frame caller initial None ==∗ frame FaultRoots.held initial None ∗ ⌜ready why⌝.
    Proof.
      exact (ServiceSite.enter _ _ _ _ _ _ _ prefix (InvokeObject 2 :: suffix)
        [] initial stack initial (checked why) (operands why)).
    Qed.

    (* The same rule now covers a nominal result with further calls
       and a pending exception with no remaining argument evaluation. *)
    Lemma finish why :
      ready why ->
      frame (FaultRoots.exported why ++ FaultRoots.held) mid (pending (answer why)) ==∗
      frame (FaultRoots.exported why ++ caller) (final why) (pending (result why)) ∗
      ⌜frame_execution body (api why) (args CheckPresence true)
         initial (result why) (final why)⌝.
    Proof.
      iIntros (Hready) "H".
      iMod (ServiceResume.exact_frame body (fast why) (args CheckPresence true) γ heap policy
        prefix (InvokeObject 2) suffix initial stack initial (answer why) mid (result why) (final why)
        (lowered _ _) (operands why) Hready (called why) with "H") as "[$ %Hrun]".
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
End FaultSafety.
