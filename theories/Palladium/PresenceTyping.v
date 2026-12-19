From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects EffectTrace.
From SnakeEyes.Iris Require Import Ownership Tracing TracingUpdates.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionFrame ExpressionOwnership ExpressionGraph ExpressionTyping CallAgreement
  SavedGlobalModel GetterHeap PresenceGraph PresenceLookup PresenceProgram PresenceRoots.

Import Watched FieldTest WatchCall.

Definition watch_exit which pinned r w :=
  r = Returned (Exception:=nat) (ObjectValue (answer which)) ∧ w = finish which pinned.

Lemma current_live p log : live (heap (Snapshot p log)) (field p).
Proof. destruct p; by exists (global_plain []). Qed.

Lemma answer_live which pinned :
  live (heap (finish which pinned)) (answer which).
Proof.
  destruct which.
  - by apply descriptor_live.
  - apply (booleans _ true).
Qed.

Section Typing.
  Context `{!objectsG Σ nat}.
  Variable γ : object_names.
  Local Notation policy := (tracing_policy heap reserve retirement γ).
  Local Notation lift proof := (lift_value_at ObjectValue _ _ _ _ proof).
  Local Notation typed api inputs := (expression_typed api table inputs γ heap policy).

  (* A later call may record an observation without changing the
     graph. Its owned result is obtained before the operands go away. *)
  Lemma same_graph held w action x t :
    effect_at action w (Returned (ObjectValue x)) t ->
    stage t = stage w -> live (heap t) x ->
    ⊢ supports_expression γ heap policy held w action.
  Proof.
    intros Hrun Heq Hlive. iApply (supports_traced _ _ _ _ _ _ _ _ _ x Hrun); first done.
    iIntros "Hs Hextra". rewrite /heap /retirement Heq.
    iFrame "Hextra". iApply (traced_root with "Hs"). by rewrite -Heq.
  Qed.

  Theorem watch_typed which pinned :
    typed (api pinned) (body_inputs (args which pinned)) (watch_exit which pinned)
      [] code initial.
  Proof.
    eapply type_local with (v := ObjectValue 22); first done.
    eapply type_local with (v := ObjectValue (function which)); first done.
    eapply type_local with (v := ObjectValue 2); first done.
    eapply type_name with (x := 6) (key := read_key); first done.
    eapply type_known; [apply test_support|exact (lift (test_at which pinned))|].
    eapply type_local with (v := ObjectValue 8); first done.
    eapply type_local with (v := ObjectValue 2); first done.
    eapply type_name with (x := 6) (key := read_key); first done.
    eapply type_known; [|exact (lift (second_at which pinned))|].
    { eapply same_graph; [exact (lift (second_at which pinned))|done|apply current_live]. }
    pose p := phase_after which pinned.
    have Hvisit : effect_at (invoke pinned 8 [field p])
        (Snapshot p []) (Returned (field p)) (finish which pinned) by done.
    eapply type_known; [|exact (lift Hvisit)|].
    { eapply same_graph; [exact (lift Hvisit)|done|apply current_live]. }
    have Hpick : effect_at (invoke pinned 22 [answer which;field p])
        (finish which pinned) (Returned (answer which)) (finish which pinned) by done.
    eapply type_known; [|exact (lift Hpick)|by constructor].
    eapply same_graph; [exact (lift Hpick)|done|apply answer_live].
  Qed.

  Corollary watch_fast_typed which pinned :
    typed (fast pinned) (body_inputs (args which pinned)) (watch_exit which pinned)
      [] code initial.
  Proof.
    apply (call_typed_iff (api pinned) _ (both_agree pinned)).
    apply watch_typed.
  Qed.
End Typing.
