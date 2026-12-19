From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine
  ExpressionEffects ExpressionFrame ExpressionRuns ExpressionOwnership ExpressionGraph
  ExpressionTyping ServiceSite PresenceGraph PresenceProgram PresenceRoots PresenceTyping.

(* Specialize the checked program at the inner call. The result of
   this one call is supplied by a separate service proof. The caller
   still owns the saved outer callee, its locals and the name literal. *)
Module PresenceResume.
  Import Watched WatchCall.
  Definition prefix := [ReadLocal 3;ReadLocal 0;ReadLocal 1;LoadNameLiteral 0].
  Definition suffix := [ReadLocal 4;ReadLocal 1;LoadNameLiteral 0;
    LookupAttribute;InvokeObject 1;InvokeObject 2].
  Definition stack := test_stack CheckPresence.
  Definition inputs pinned := body_inputs (args CheckPresence pinned).
  Definition caller pinned := input_roots table (inputs pinned).
  Definition next pinned := Snapshot (phase_after CheckPresence pinned) [].
  Definition result := Returned (Exception:=nat) (ObjectValue 26).

  Section Trace.
    Variable pinned : bool.
    Local Notation before := (ServiceSite.before (fast pinned) table (inputs pinned)).
    Local Notation after := (ServiceSite.after (fast pinned) table (inputs pinned)).
    Local Notation action := (instruction_effect (fast pinned) table (inputs pinned)).

    Lemma operands : before prefix [] initial stack initial.
    Proof.
      exists (Returned (ObjectValue 22)), initial. split; first done.
      exists (Returned (ObjectValue 3)), initial. split; first done.
      exists (Returned (ObjectValue 2)), initial. split; first done.
      by exists (Returned (ObjectValue 6)), initial.
    Qed.

    Lemma called : action (InvokeObject 2) stack initial result (next pinned).
    Proof.
      exact (proj2 (lift_value_at ObjectValue _ _ _ _ (test_at CheckPresence pinned)
        result (next pinned)) (conj eq_refl eq_refl)).
    Qed.

    Lemma resumed :
      after stack (InvokeObject 2) suffix result (next pinned)
        result (finish CheckPresence pinned).
    Proof.
      apply expression_invoke. exists (Returned (ObjectValue 8)), (next pinned). split; first done.
      apply expression_invoke. exists (Returned (ObjectValue 2)), (next pinned). split; first done.
      apply expression_invoke. exists (Returned (ObjectValue 6)), (next pinned). split; first done.
      pose p := phase_after CheckPresence pinned.
      pose v := Returned (Exception:=nat) (ObjectValue (field p)).
      apply expression_invoke. exists v, (next pinned). split.
      { exact (proj2 (lift_value_at ObjectValue _ _ _ _ (second_at CheckPresence pinned)
          v (next pinned)) (conj eq_refl eq_refl)). }
      apply expression_invoke. exists v, (finish CheckPresence pinned). split.
      { have Hvisit : effect_at (invoke pinned 8 [field p])
          (next pinned) (Returned (field p)) (finish CheckPresence pinned) by done.
        exact (proj2 (lift_value_at ObjectValue _ _ _ _ Hvisit
          v (finish CheckPresence pinned)) (conj eq_refl eq_refl)). }
      apply expression_invoke. exists result, (finish CheckPresence pinned). split.
      { have Hfirst : effect_at (invoke pinned 22 [26;field p])
          (finish CheckPresence pinned) (Returned 26) (finish CheckPresence pinned) by done.
        exact (proj2 (lift_value_at ObjectValue _ _ _ _ Hfirst
          result (finish CheckPresence pinned)) (conj eq_refl eq_refl)). }
      by apply expression_return.
    Qed.

    Lemma original :
      frame_execution body (api pinned) (args CheckPresence pinned) initial
        (Returned 26) (finish CheckPresence pinned).
    Proof.
      apply guarded.
      destruct (ServiceSite.compose _ _ _ _ _ _ _ _ _ _ _ _ _ _ operands called resumed)
        as (k & r & σ & Hrun & -> & ->).
      exists code, k. split; [apply lowered|exact Hrun].
    Qed.
  End Trace.

  Section Roots.
    Context `{!objectsG Σ nat}.
    Variable γ : object_names.
    Variable pinned : bool.
    Local Notation policy := (tracing_policy heap reserve retirement γ).
    Local Notation frame := (protected_frame γ heap policy).
    Local Notation test := (test_roots CheckPresence pinned).

    Definition ready :=
      expression_typed (fast pinned) table (inputs pinned) γ heap policy
        (watch_exit CheckPresence pinned) stack (InvokeObject 2 :: suffix) initial.

    Theorem prepare :
      frame (caller pinned) initial None ==∗ frame test initial None ∗ ⌜ready⌝.
    Proof.
      exact (ServiceSite.enter _ _ _ _ _ _ _ prefix (InvokeObject 2 :: suffix)
        [] initial stack initial (watch_fast_typed γ CheckPresence pinned) (operands pinned)).
    Qed.

    Theorem continue :
      ready ->
      frame (26 :: test) (next pinned) None ==∗
      frame (26 :: caller pinned) (finish CheckPresence pinned) None ∗
      ⌜frame_execution body (api pinned) (args CheckPresence pinned) initial
         (Returned 26) (finish CheckPresence pinned)⌝.
    Proof.
      iIntros (Hready) "H".
      iMod (ServiceSite.leave _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Hready (called pinned) (resumed pinned) with "H") as "[$ _]".
      iModIntro. iPureIntro. apply original.
    Qed.
  End Roots.
End PresenceResume.
