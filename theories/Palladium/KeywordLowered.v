From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame FrameControl
  FrameSteps FrameBody SortCheck StackWP InvocationContracts BlockControl BlockBody Normalize
  NormalizeRuns NormalizeReady ParameterPlan KeywordPack KeywordNative KeywordGraph KeywordStackWP.

Section Lowered.
  Context `{EqDecision Name} {W Frame : Type}
    `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Variable err : Id.
  Variable choose : Id -> list Id -> W -> destination Frame keyword_shape.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation native := (keyword_participant tm signature err).
  Local Notation original := (mixed choose (frame_participant api bodies) native).
  Local Notation source := (stack_semantics original).
  Local Notation blocks := (λ k, normalize_body (bodies k)).
  Local Notation python := (block_participant api blocks).
  Local Notation lowered := (mixed choose python native).
  Local Notation runtime := (physical δ (graph_runtime heap γ id extra)).

  (* Preserve the source-level contract while executing normalized
     code. The adapter is the same participant on both stacks. *)
  Theorem link_lowered_keywords :
    defaults_live heap signature ->
    (∀ w, live (heap w) err) ->
    (∀ w, extra w None ==∗ extra w (Some err)) ->
    (∀ f xs w k, choose f xs w = PythonFrame k ->
       is_Some (analyze_frame (bodies k) (length xs))) ->
    (∀ k f xs w, choose f xs w = PythonFrame k ->
       stack_frame_ready (replace_calls api (call source)) bodies source γ heap extra k f xs w) ->
    ⊢ call_spec source runtime (root γ) (stack_call lowered δ).
  Proof.
    intros Hdefaults Herr Hraise Hcheck Hready.
    iApply (refine_call_spec source (stack_semantics lowered)).
    - intros f xs w out t. by apply (normalized_calls api bodies choose native Hcheck).
    - iApply (link_keyword_stack tm signature err choose python γ heap extra δ
        Hdefaults Herr Hraise).
      iIntros "!>" (key) "Hcalls".
      iApply (python_block_open api blocks native (stack_semantics lowered) γ heap extra key δ
        with "Hcalls").
      intros f xs w Hsel. eapply normalized_stack_ready; [exact Hcheck|exact Hsel|by apply Hready].
  Qed.
End Lowered.
