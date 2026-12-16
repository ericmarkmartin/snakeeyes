From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants
  CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP
  Expression ExpressionEval ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionFrame ExpressionEntry ExpressionFrameRoots FrameControl FrameSteps SortServices
  ParticipantSum MemberRuns Flow FlowCompiler FlowCheck FlowControl FlowRuns FlowTyping FlowWP.

Section Body.
  Context `{EqDecision Name} {W L Frame Native A B C K : Type} `{Countable Id, !objectsG Σ Id}.
  Variable api : expression_runtime W Id.
  Variable boolean : Id -> option bool.
  Variable bodies : L -> Flow.routine Name Id.
  Variable host : participant W Id Id Frame A B.
  Local Notation python := (flow_participant api boolean bodies).
  Variable member : participant_embedding python host.
  Variable choose : Id -> list Id -> W -> destination Frame Native.
  Variable native : participant W Id Id (option Native) C K.
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation embedded := (nested_member member (python_member choose host native)).
  Local Notation effective := (replace_calls api (call m)).
  Variable key : L.
  Local Notation b := (bodies key).
  Local Notation body := (Flow.header b).
  Local Notation target := (PythonFrame (Native:=Native) (member_label member key)).

  Theorem executed_flow_member f xs w r u :
    enter m target f xs w r u <-> flow_execution b effective boolean xs w r u.
  Proof.
    rewrite -(local_flow_entry api boolean bodies (call m) key f). apply (executed_member p embedded).
  Qed.

  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Local Notation policy := (private_roots extra).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation hold := (root γ).
  Local Notation refs := (positional_refs hold).

  Definition flow_ready xs w :=
    ∃ program, object_flow b (length xs) = Some program ∧
      Forall (live (heap w)) (body_roots body) ∧
      route_services effective boolean (Flow.table b) γ heap policy SharedCalls
        program (body_inputs xs) w.

  Lemma checked_flow f xs w :
    flow_ready xs w ->
    ∃ program, lower_routine b xs = Some program ∧ Forall (live (heap w)) (body_roots body) ∧
      routes_typed effective boolean (Flow.table b) γ heap policy SharedCalls
        (frame_result (enter m target f xs) w) program (body_inputs xs) w.
  Proof.
    intros (program & Hcheck & Hlive & Hservices).
    apply object_flow_iff in Hcheck as [Hlower Hsort].
    exists program. split; first done. split; first done.
    eapply check_routes_typed; [exact Hsort|exact Hservices|].
    intros [[x|z]|e] t Hr Hrun; [|done|].
    - exists (Returned x). split; first done. apply executed_flow_member.
      split; first by exists program. by rewrite (compile_routine _ _ _ _ _ _ _ _ Hlower).
    - exists (Raised e). split; first done. apply executed_flow_member.
      split; first by exists program. by rewrite (compile_routine _ _ _ _ _ _ _ _ Hlower).
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable δ : gname.
  Local Notation shared := (physical δ core).
  Local Notation calls := (call_spec m shared hold (stack_call p δ)).
  Local Notation implements := (body_spec m shared hold target (stack_body p δ target)).

  Theorem flow_from_runtime :
    (□ ∀ f xs w, ⌜choose f xs w = target⌝ -∗
      hold f -∗ refs xs -∗ core w None -∗
      hold f ∗ refs xs ∗ core w None ∗ ⌜flow_ready xs w⌝) -∗
    calls -∗ implements.
  Proof.
    iIntros "#Hready #Hcalls !>" (f xs w Hsel) "Hf Hxs [Ht Hcore]".
    iDestruct ("Hready" $! f xs w with "[//] Hf Hxs Hcore")
      as "(Hf & Hxs & Hcore & %Hready)".
    destruct (checked_flow f _ _ Hready) as (program & Hlower & Hlive & Htyped).
    iIntros (ks Φ) "Hk". cbn [begin_body mixed start_mixed].
    rewrite (member_start member). cbn [launch flow_participant].
    rewrite (start_routes _ _ _ Hlower).
    iApply (sequential_update (stack_sequence p) δ).
    iMod (frame_load body γ heap extra xs w Hlive with "Hxs Hcore") as "[Hcode Hframe]".
    iModIntro.
    iApply (routes_wp api boolean bodies host member native m γ δ heap extra (Flow.table b)
      ks Φ (enter m target f xs) w program (body_inputs xs) w Htyped
      with "Hcalls Ht Hframe").
    iIntros (out after Hrun) "Ht Hframe".
    iMod (frame_unload body γ heap extra xs after out with "Hcode Hframe")
      as "(Hxs & Hresult & Hcore)".
    iModIntro. iApply ("Hk" $! out). iExists after. by iFrame.
  Qed.

  Corollary flow_open :
    (∀ f xs w, choose f xs w = target -> flow_ready xs w) ->
    calls -∗ implements.
  Proof.
    intros Hready. iIntros "Hcalls". iApply (flow_from_runtime with "[] Hcalls").
    iIntros "!>" (f xs w Hsel) "Hf Hxs Hcore". iFrame. iPureIntro. by eapply Hready.
  Qed.
End Body.
