From iris.base_logic.lib Require Import iprop.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionFrame ExpressionBoundary
  FrameControl FrameSteps FrameBody SortServices SortCheck SortReuse
  Block BlockControl BlockCheck BlockTyping BlockBody BlockProgram
  Normalize NormalizeCheck NormalizeRuns NormalizeBody.

Section Ready.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation blocks := (λ k, normalize_body (bodies k)).
  Local Notation p := (mixed choose (block_participant api blocks) native).
  Local Notation m := (stack_semantics p).
  Local Notation target := (replace_calls api (call m)).
  Local Notation original :=
    (stack_semantics (mixed choose (frame_participant api bodies) native)).

  (* An existing Python proof is enough. InvokeObject on the target
     may call back into either language. The only call premise is a
     projection of its completed executions to the existing proof. *)
  Theorem normalize_ready {Other} (high : call_semantics W Id Id Frame Other) key f xs w code :
    analyze_frame (bodies key) (length xs) = Some code ->
    (∀ f xs w r t, call m f xs w r t -> call high f xs w r t) ->
    stack_frame_ready (replace_calls api (call high)) bodies high γ heap extra key f xs w ->
    block_ready target blocks m γ heap extra key f xs w.
  Proof.
    intros Hcheck Hcalls Hready.
    destruct (ready_services bodies γ heap extra _ _ _ _ _ _ _ Hcheck Hready)
      as [Hlive Hservice].
    destruct (proj2 (normalized_object _ _) (ex_intro _ code Hcheck)) as [program Hprogram].
    apply (block_on_stack choose api blocks native γ heap extra key f xs w program Hprogram).
    - by rewrite normalized_roots.
    - apply analyze_frame_iff in Hcheck as [Hlower _].
      apply object_block_iff in Hprogram as [Hblock _].
      have Hpool : body_pool (returning (normalize_body (bodies key))) = body_pool (bodies key).
      { unfold normalize_body. by destruct (body_statement (bodies key)). }
      cbn beta. rewrite Hpool.
      eapply (normalized_services target γ heap extra SharedCalls); [exact Hlower|exact Hblock|].
      eapply project_call_services; [exact Hcalls|exact Hservice].
  Qed.

  Theorem normalized_stack_ready key f xs w :
    (∀ g ys u k, choose g ys u = PythonFrame k ->
       is_Some (analyze_frame (bodies k) (length ys))) ->
    choose f xs w = PythonFrame key ->
    stack_frame_ready (replace_calls api (call original)) bodies original γ heap extra key f xs w ->
    block_ready target blocks m γ heap extra key f xs w.
  Proof.
    intros Hchecked Hsel Hready. destruct (Hchecked _ _ _ _ Hsel) as [code Hcode].
    apply (normalize_ready original key f xs w code Hcode); last done.
    intros g ys u r t. by apply (normalized_calls api bodies choose native Hchecked).
  Qed.
End Ready.
