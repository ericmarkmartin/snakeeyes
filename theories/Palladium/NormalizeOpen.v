From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  FrameControl FrameSteps FrameBody FrameChecked StackWP SortCheck SortLegacy BlockControl
  BlockBody Normalize NormalizeReady.

Section Open.
  Context `{EqDecision Name} {W Frame Native C K : Type}
    `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation original := (stack_semantics (mixed choose (frame_participant api bodies) native)).
  Local Notation code := (λ k, normalize_body (bodies k)).
  Local Notation p := (mixed choose (block_participant api code) native).
  Local Notation m := (stack_semantics p).
  Local Notation runtime := (physical δ (graph_runtime heap γ id extra)).
  Local Notation ready := (stack_frame_ready (replace_calls api (call original)) bodies
    original γ heap extra).
  Local Notation calls := (call_spec m runtime (root γ) (stack_call p δ)).
  Local Notation implements key :=
    (body_spec m runtime (root γ) (PythonFrame key) (stack_body p δ (PythonFrame key))).

  (* The native participant is arbitrary. Its calling convention may
     require a private invariant, for instance installed method entries.
     Open that invariant only when a Python frame actually starts. *)
  Theorem normalized_open (valid : W -> Prop) :
    (∀ w, extra w None -∗ ⌜valid w⌝) ->
    (∀ f xs w key, choose f xs w = PythonFrame key ->
       is_Some (analyze_frame (bodies key) (length xs))) ->
    (∀ key f xs w, choose f xs w = PythonFrame key -> valid w -> ready key f xs w) ->
    ⊢ □ ∀ key, calls -∗ implements key.
  Proof.
    intros Hvalid Hchecked Hready. iIntros "!>" (key) "Hcalls".
    iApply (python_block_from_runtime api code native m γ heap extra key δ with "[] Hcalls").
    iIntros "!>" (f xs w Hsel) "Hf Hxs [Hstore Hextra]".
    iDestruct (Hvalid with "Hextra") as %Hw. iFrame. iPureIntro.
    eapply normalized_stack_ready; [exact Hchecked|exact Hsel|by apply Hready].
  Qed.

  (* A frame built entirely of object loads and calls has no other
     service sites. Unknown callees still require the real dispatcher. *)
  Corollary normalized_checked :
    (∀ key f xs w, choose f xs w = PythonFrame key ->
      check_frame (bodies key) (length xs) = true ∧
      Forall (live (heap w)) (body_roots (bodies key))) ->
    ⊢ □ ∀ key, calls -∗ implements key.
  Proof.
    intros Hcheck. apply (normalized_open (λ _, True)).
    - by intros w; iIntros "_".
    - intros f xs w k Hsel. destruct (Hcheck _ _ _ _ Hsel) as [Hframe _].
      apply check_frame_analysis in Hframe as (ops & Hcode & _). by exists ops.
    - intros key f xs w Hsel _. destruct (Hcheck _ _ _ _ Hsel) as [Hframe Hlive].
      by apply checked_on_stack.
  Qed.
End Open.
