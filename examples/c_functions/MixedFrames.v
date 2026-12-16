From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Tracing Result Effects EffectTrace Lookup
  HookOverride RetainedHook Interop NativeExamples CallStack Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership RootList Collection Tracing TracingUpdates
  MethodGraph HookOverride.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine ExpressionEffects
  ExpressionOwnership ExpressionBoundary ExpressionTyping ExpressionFrame ExpressionEntry
  ExpressionHook ExpressionHookOwnership ExpressionRelayHook FrameControl FrameSteps
  FrameOpenTyping FrameBody FrameCaller StackCallbacks StackCallbackGraph ExpressionProduct.
From SnakeEyes.CAPI Require Import NativeMachine.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge MixedCallbacks.

Local Open Scope nat_scope.
Definition object_graph (w : observed * state) := field_heap w.1.1.

Lemma extend_exact {W Id A S} (action : effect W A Id) w r u (s : S) :
  effect_at action w r u -> effect_at (extend_effect action) (w,s) r (u,s).
Proof.
  intros H out [v t]. unfold extend_effect. cbn [fst snd]. rewrite H. naive_solver.
Qed.

Section Graph.
  Context `{!objectsG Σ nat}.
  Variable ptr : pointers nat.
  Variable syms : symbols.

  (* The old descriptor has one independent owner. The C table is
     static across ordinary Python operations and remains available
     to a native callee at any recursion depth. *)
  Definition mixed_resources γ (w : observed * state) err : iProp Σ :=
    callback_resources γ w.1.1 err ∗ ⌜linked syms w.2⌝.

  Variable model : lookup_model hook_world nat unit.
  Variable expected : api_result nat unit.
  Variable final : hook_world.
  Hypothesis Hupdate : reader_update (Σ:=Σ) model expected final.
  Local Notation p := (mixed_program ptr syms model).
  Local Notation m := (stack_semantics p).
  Local Notation api := (replace_calls (callback_interface model) (call m)).
  Local Notation result := (field_result expected).
  Local Notation action := (lift_value ObjectValue (lookup_field api 2 6)).
  Local Notation policy γ := (private_roots (mixed_resources γ)).

  Lemma mixed_read_effect log σ :
    effect_at action ((hook_start,log),σ) result ((final,log),σ).
  Proof.
    apply lift_value_at, extend_exact, extend_exact, dynamic_attribute_at.
    exact (proj1 Hupdate).
  Qed.

  Lemma mixed_read_support γ held log σ :
    ⊢ supports_expression γ object_graph (policy γ) held ((hook_start,log),σ) action.
  Proof.
    iApply (supports_exact _ _ _ _ _ _ _ _ (mixed_read_effect log σ)).
    iIntros "[H Hheld]". iDestruct "H" as (outside) "(Hs & (Hfacts & Hd) & %Hlink)".
    iMod (proj2 Hupdate γ _ with "[$Hs $Hfacts]") as "([Hs Hfacts] & Hr)".
    iModIntro. iApply (recover_ledger γ object_graph (mixed_resources γ)
      (result_roots result ++ held) ((final,log),σ) (pending result) _
      with "Hs [$Hfacts $Hd] [Hheld Hr]").
    - done.
    - by destruct expected; rewrite /= list_roots_cons; iFrame.
  Qed.

  Lemma mixed_read_ready γ f log σ :
    stack_frame_ready api callback_bodies m γ object_graph (mixed_resources γ)
      ReaderFrame f [] ((hook_start,log),σ).
  Proof.
    exists read_code. split; first apply compile_read. split.
    { change (Forall (live (field_heap hook_start)) [12;2;6]).
      constructor; [by exists hook_object|]. constructor; [by exists hook_subject|].
      constructor; [by exists hook_object|done]. }
    have Hresult : frame_result (enter m (PythonFrame ReaderFrame) f [])
        ((hook_start,log),σ) result ((final,log),σ).
    { exists (name_exception (λ _ : unit, 7) expected). split; first done.
      apply mixed_reader. split; last done. split; last done.
      by apply (read_execution _ _ _ (proj1 Hupdate)). }
    apply reuse_expression. eapply type_constant with (x:=2); first done.
    eapply type_name with (x:=6) (key:=field_key); first done.
    eapply type_known with (r:=result) (after:=((final,log),σ)).
    - apply mixed_read_support.
    - apply mixed_read_effect.
    - by destruct expected; first constructor.
  Qed.

  Theorem mixed_frame_ready γ key f xs w :
    choose_entry f xs w = PythonFrame key ->
    stack_frame_ready api callback_bodies m γ object_graph (mixed_resources γ) key f xs w.
  Proof.
    destruct w as [[world log] σ]. destruct key.
    - intros Hsel. apply callback_caller in Hsel as (fn & x & ->).
      eapply (caller_open _ _ _ _ _ _ _ _ _ _ _ 14); first done.
      + exists hook_object. by destruct world as [[] es].
      + intros out after Hcall. by apply mixed_caller.
    - intros Hsel. unfold choose_entry in Hsel. cbn [fst] in Hsel.
      apply callback_reader in Hsel as [-> ->]. apply mixed_read_ready.
  Qed.
End Graph.
