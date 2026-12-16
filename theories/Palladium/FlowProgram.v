From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack CallExecution Participants NativeStack NativeStackRuns.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression StackWP StackNative
  StackGraph StackProgram SegmentMember Flow FlowControl FlowBody.

Section Host.
  Context {W Frame A B : Type}
    `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable host : participant W Id Id Frame A B.
  Variable err : Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation p := (mixed choose host (callbacks (reject_call err))).
  Local Notation m := (stack_semantics p).
  Local Notation runtime := (physical δ (graph_runtime heap γ id extra)).
  Local Notation linked := (call_spec m runtime (root γ) (stack_call p δ)).
  Local Notation implements k := (body_spec m runtime (root γ) k (stack_body p δ k)).

  Theorem link_graph_host :
    (∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x]) ->
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    (□ ∀ key, linked -∗ implements (PythonFrame key)) -∗ linked.
  Proof.
    iIntros (Hunary Herr Hraise) "#Hhost".
    iApply (link_native_stack m host (reject_call err) δ _ _).
    - by apply executed_echo.
    - by apply executed_relay.
    - by iApply graph_copy_reference.
    - done.
    - iApply (graph_fallback γ heap extra m (reject_call err) δ err).
      + by intros.
      + intros f xs w Hsel. by apply native_external_run.
      + exact Herr.
      + exact Hraise.
  Qed.
End Host.

Section Flow.
  Context `{EqDecision Name} {W Frame Id : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : Frame -> Flow.routine Name Id.
  Variable err : Id.
  Local Notation python := (flow_participant api boolean bodies).
  Local Notation native := (callbacks (W:=W) (reject_call err)).
  Definition flow_program := mixed choose python native.
  Local Notation m := (stack_semantics flow_program).

  Context `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation runtime := (physical δ (graph_runtime heap γ id extra)).

  Theorem link_flow_stack :
    (∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x]) ->
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    (∀ key f xs w, choose f xs w = PythonFrame key ->
      flow_ready api boolean bodies python choose native key γ heap extra xs w) ->
    ⊢ call_spec m runtime (root γ) (stack_call flow_program δ).
  Proof.
    intros Hunary Herr Hraise Hready.
    iApply (link_graph_host choose python err γ heap extra δ Hunary Herr Hraise).
    iIntros "!>" (key) "#Hcalls".
    iApply (flow_open api boolean bodies python (direct_member python)
      choose native key γ heap extra δ with "Hcalls").
    intros f xs w. apply Hready.
  Qed.
End Flow.
