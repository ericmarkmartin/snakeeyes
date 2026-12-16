From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack Participants.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Execution Binding SequentialWP StackWP
  Expression ExpressionMachine ExpressionEffects ExpressionOwnership ExpressionBoundary
  ExpressionFrame ExpressionEntry ExpressionFrameRoots FrameControl FrameSteps FrameBody
  Segment SegmentSoundness ParticipantSum MemberWP FrameMember.

Section Body.
  Context `{EqDecision Name} {W L Frame Native A B C K : Type}
    `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable bodies : L -> expression_body Name Id.
  Variable host : participant W Id Id Frame A B.
  Variable member : participant_embedding (frame_participant api bodies) host.
  Variable native : participant W Id Id (option Native) C K.
  Variable m : call_semantics W Id Id Frame Native.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable key : L.
  Variable δ : gname.
  Local Notation p := (mixed (resolve m) host native).
  Local Notation embedded := (nested_member member (python_member (resolve m) host native)).
  Local Notation segment := (member_segment api bodies host member).
  Local Notation body := (bodies key).
  Local Notation label := (member_label member key).
  Local Notation target := (PythonFrame label).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation shared := (physical δ core).
  Local Notation hold := (root γ).
  Local Notation refs := (positional_refs hold).
  Local Notation calls := (call_spec m shared hold (stack_call p δ)).
  Local Notation effective := (replace_calls api (call m)).
  Local Notation ready :=
    (stack_frame_ready effective (λ _, body) m γ heap extra label).

  (* Prove the original source frame at its host label. Its internal
     operands can coexist with callers saved by any other member. *)
  Theorem member_frame_from_runtime :
    (□ ∀ f xs w, ⌜resolve m f xs w = target⌝ -∗
      hold f -∗ refs xs -∗ core w None -∗
      hold f ∗ refs xs ∗ core w None ∗ ⌜ready f xs w⌝) -∗
    calls -∗ body_spec m shared hold target (stack_body p δ target).
  Proof.
    iIntros "#Hready #Hcalls !>" (f xs w Hsel) "Hf Hxs [Ht Hcore]".
    iDestruct ("Hready" $! f xs w with "[//] Hf Hxs Hcore")
      as "(Hf & Hxs & Hcore & %Hready)".
    destruct Hready as (code & Hlower & Hlive & Htyped).
    iIntros (ks Φ) "Hk". cbn [begin_body mixed start_mixed].
    rewrite (member_start member). cbn [launch frame_participant].
    rewrite (start_lowered _ _ _ Hlower).
    iApply (sequential_update (stack_sequence p) δ).
    iMod (frame_load body γ heap extra xs w Hlive with "Hxs Hcore") as "[Hcode Hframe]".
    iModIntro.
    iApply (segment_typed_wp api host segment native m γ δ heap extra (body_pool body)
      (body_inputs xs) ks Φ (frame_result (enter m target f xs) w) [] code w Htyped
      with "Hcalls Ht Hframe").
    iIntros (r after Hr) "Ht Hframe".
    destruct Hr as (out & -> & Hrun).
    have Hpending : pending (tagged_exit ObjectValue out) = pending out by destruct out.
    iEval (rewrite Hpending) in "Ht Hframe".
    iApply (wp_member_step p embedded δ
      (FrameCode (body_pool body) (body_inputs xs) (Complete (tagged_exit ObjectValue out)))
      ks (after,pending out) with "Ht").
    { do 2 eexists. apply FrameRespond. }
    iIntros (act last Hact) "Ht". apply respond_unique in Hact as [-> ->].
    iMod (frame_unload body γ heap extra xs after out with "Hcode Hframe")
      as "(Hxs & Hresult & Hcore)".
    iModIntro. iApply ("Hk" $! out). iExists after. by iFrame.
  Qed.

  Corollary member_frame_open :
    (∀ f xs w, resolve m f xs w = target -> ready f xs w) ->
    calls -∗ body_spec m shared hold target (stack_body p δ target).
  Proof.
    intros Hready. iIntros "Hcalls". iApply (member_frame_from_runtime with "[] Hcalls").
    iIntros "!>" (f xs w Hsel) "Hf Hxs Hcore". iFrame. iPureIntro. by apply Hready.
  Qed.
End Body.
