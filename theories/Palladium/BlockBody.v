From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants
  CallExecution.
From SnakeEyes.Iris Require Import Contract Effects Ownership Size Methods ItemCalls Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP
  Expression ExpressionEval ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionFrame ExpressionEntry ExpressionFrameRoots FrameSteps SortServices
  Block BlockCompiler BlockControl BlockRuns BlockCheck BlockTyping BlockWP.

Section Ready.
  Context `{EqDecision Name} {W Frame Native : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable key : Frame.
  Local Notation b := (bodies key).
  Local Notation body := (returning b).
  Local Notation target := (PythonFrame (Native:=Native) key).

  Definition block_ready f xs w :=
    ∃ program, lower_block b xs = Some program ∧ Forall (live (heap w)) (body_roots body) ∧
      segments_typed api (body_pool body) γ heap (private_roots extra) SharedCalls
        (frame_result (enter m target f xs) w) program (body_inputs xs) w.

  Lemma object_block_ready f xs w program :
    object_block b (length xs) = Some program ->
    Forall (live (heap w)) (body_roots body) ->
    block_services api (body_pool body) γ heap (private_roots extra) SharedCalls
      program (body_inputs xs) w ->
    (∀ out t, block_execution b api xs w out t -> enter m target f xs w out t) ->
    block_ready f xs w.
  Proof.
    intros Hcheck Hlive Hservices Hentry. apply object_block_iff in Hcheck as [Hlower Hsort].
    exists program. split; first done. split; first done.
    eapply check_segments_typed; [exact Hsort|exact Hservices|].
    intros [[v|z]|err] t Hr Hrun; [|done|].
    - exists (Returned v). split; first done. apply Hentry.
      split; first by exists program. by rewrite (compile_block _ _ _ _ _ _ _ Hlower).
    - exists (Raised err). split; first done. apply Hentry.
      split; first by exists program. by rewrite (compile_block _ _ _ _ _ _ _ Hlower).
  Qed.
End Ready.

Section Body.
  Context `{EqDecision Name} {W Frame Native C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> local_block Name Id.
  Variable native : participant W Id Id (option Native) C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable key : Frame.
  Local Notation body := (returning (bodies key)).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation target := (PythonFrame (Native:=Native) key).
  Local Notation hold := (root γ).
  Local Notation refs := (positional_refs hold).
  Local Notation python := (block_participant api bodies).
  Local Notation p := (mixed (resolve m) python native).
  Local Notation effective := (replace_calls api (call m)).
  Local Notation ready := (block_ready effective bodies m γ heap extra key).

  Context `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.
  Local Notation runtime := (physical δ core).
  Local Notation calls := (call_spec m runtime hold (stack_call p δ)).
  Local Notation implements := (body_spec m runtime hold target (stack_body p δ target)).

  Theorem python_block_from_runtime :
    (□ ∀ f xs w, ⌜resolve m f xs w = target⌝ -∗
      hold f -∗ refs xs -∗ core w None -∗
        hold f ∗ refs xs ∗ core w None ∗ ⌜ready f xs w⌝) -∗
    calls -∗ implements.
  Proof.
    iIntros "#Hready #Hcalls !>" (f xs w Hsel) "Hf Hxs [Ht Hcore]".
    iDestruct ("Hready" $! f xs w with "[//] Hf Hxs Hcore")
      as "(Hf & Hxs & Hcore & %Hready)".
    destruct Hready as (program & Hlower & Hlive & Htyped).
    iIntros (ks Φ) "Hk". cbn [begin_body mixed start_mixed launch block_participant].
    rewrite (block_lowered _ _ _ Hlower).
    iApply (sequential_update (stack_sequence p) δ).
    iMod (frame_load body γ heap extra xs w Hlive with "Hxs Hcore") as "[Hcode Hframe]".
    iModIntro.
    iApply (segments_wp api bodies native m γ δ heap extra (body_pool body)
      ks Φ (enter m target f xs) w program (body_inputs xs) w Htyped
      with "Hcalls Ht Hframe").
    iIntros (out after Hrun) "Ht Hframe".
    iMod (frame_unload body γ heap extra xs after out with "Hcode Hframe")
      as "(Hxs & Hresult & Hcore)".
    iModIntro. iApply ("Hk" $! out). iExists after. by iFrame.
  Qed.

  Theorem python_block_open :
    (∀ f xs w, resolve m f xs w = target -> ready f xs w) -> calls -∗ implements.
  Proof.
    intros Hready. iIntros "Hcalls". iApply (python_block_from_runtime with "[] Hcalls").
    iIntros "!>" (f xs w Hsel) "Hf Hxs Hcore". iFrame. iPureIntro. by apply Hready.
  Qed.
End Body.
