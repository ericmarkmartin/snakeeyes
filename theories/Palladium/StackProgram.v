From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallStack CallExecution Participants NativeStack NativeStackRuns.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  FrameControl FrameSteps FrameBody StackWP StackNative StackGraph.

Definition reject_call {W Id} (err : Id) : positional W Id Id :=
  λ _ _ w r after, r = Raised err ∧ after = w.

Section Program.
  Context `{EqDecision Name} {W Frame Id : Type}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable err : Id.
  Local Notation python := (frame_participant api bodies).
  Local Notation native := (callbacks (W:=W) (reject_call err)).
  Definition stack_program := mixed choose python native.
  Local Notation p := stack_program.
  Local Notation m := (stack_semantics p).

  Context `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation runtime := (physical δ (graph_runtime heap γ id extra)).

  (* Resolve only unary calls to these two native functions. Unknown
     objects and unsupported arities reach the explicit error path.
     Each Python proof sees exactly the call behavior of this stack. *)
  Theorem link_graph_stack :
    (∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x]) ->
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    (∀ key f xs w, choose f xs w = PythonFrame key ->
       stack_frame_ready (replace_calls api (call m)) bodies m γ heap extra key f xs w) ->
    ⊢ call_spec m runtime (root γ) (stack_call p δ).
  Proof.
    intros Hunary Herr Hraise Hready.
    iApply (link_native_stack m python (reject_call err) δ _ _).
    - by apply executed_echo.
    - by apply executed_relay.
    - by iApply graph_copy_reference.
    - iIntros "!>" (key) "Hcalls".
      iApply (python_frame_open api bodies native m γ heap extra key δ with "Hcalls").
      by intros f xs w Hsel; apply Hready.
    - iApply (graph_fallback γ heap extra m (reject_call err) δ err).
      + by intros.
      + intros f xs w Hsel. by apply native_external_run.
      + exact Herr.
      + exact Hraise.
  Qed.
End Program.
