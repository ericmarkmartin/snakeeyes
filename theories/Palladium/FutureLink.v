From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples NativeStack
  CallStack CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  FrameControl FrameSteps FrameBody StackWP StackGraph StackProgram
  FutureProgram FutureProof.

(* One client of path_ready. The Python proof still sees the
   full interface. The resulting Iris service runs the stack with
   the smaller interface, including on recursive entries. *)
Section Link.
  Context `{EqDecision Name} {W Frame : Type}
    `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api implementation : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable err : Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation original := (stack_semantics (stack_program choose api bodies err)).
  Local Notation small := (stack_program choose implementation bodies err).
  Local Notation runtime := (physical δ (graph_runtime heap γ id extra)).

  Theorem link_path :
    path_registry choose bodies (callbacks (reject_call err)) api implementation ->
    (∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x]) ->
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    (∀ key f xs w, choose f xs w = PythonFrame key ->
      stack_frame_ready (replace_calls api (call original)) bodies original γ heap extra
        key f xs w) ->
    ⊢ call_spec (stack_semantics small) runtime (root γ) (stack_call small δ).
  Proof.
    intros Hregistry Hunary Herr Hraise Hready.
    iApply (link_graph_stack choose implementation bodies err γ heap extra δ);
      [done|done|done|].
    intros key f xs w Hsel.
    apply (proj1 (path_ready choose bodies (callbacks (reject_call err))
      api implementation Hregistry γ heap extra key f xs w Hsel)). by apply Hready.
  Qed.
End Link.
