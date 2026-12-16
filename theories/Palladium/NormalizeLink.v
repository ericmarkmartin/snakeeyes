From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples
  CallExecution NativeStack.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame FrameSteps
  FrameBody SortCheck StackWP StackProgram BlockProgram InvocationContracts
  Normalize NormalizeRuns NormalizeReady.

Section Link.
  Context `{EqDecision Name} {W Frame : Type} `{Countable Id, !objectsG Σ Id,
    !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable choose : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable err : Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation p := (block_program choose api (λ k, normalize_body (bodies k)) err).
  Local Notation source := (stack_semantics (stack_program choose api bodies err)).
  Local Notation runtime := (physical δ (graph_runtime heap γ id extra)).

  (* Keep the observable call relation and all ownership obligations
     from the original program. Execute the newly generated frames,
     using the same native callbacks and fallback error. *)
  Theorem link_normalized_stack :
    (∀ f xs w k, choose f xs w = NativeEntry k -> ∃ x, xs = [x]) ->
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    (∀ f xs w k, choose f xs w = PythonFrame k ->
       is_Some (analyze_frame (bodies k) (length xs))) ->
    (∀ k f xs w, choose f xs w = PythonFrame k ->
       stack_frame_ready (replace_calls api (call source)) bodies source γ heap extra k f xs w) ->
    ⊢ call_spec source runtime (root γ) (stack_call p δ).
  Proof.
    intros Hnative Herr Hraise Hcheck Hready.
    iApply (refine_call_spec source (stack_semantics p)).
    - intros f xs w out t.
      by apply (normalized_calls api bodies choose (callbacks (reject_call err)) Hcheck).
    - iApply (link_block_stack choose api _ err γ heap extra δ Hnative Herr Hraise).
      intros key f xs w Hsel.
      eapply normalized_stack_ready; [exact Hcheck|exact Hsel|by apply Hready].
  Qed.
End Link.
