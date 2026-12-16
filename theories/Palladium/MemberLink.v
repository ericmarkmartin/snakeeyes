From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Text Interop CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  FrameControl FrameSteps FrameBody StackWP ParticipantSum FrameMember FrameMemberWP
  ParameterPlan KeywordPack KeywordNative KeywordGraph KeywordMemberWP.

Section Link.
  Context `{EqDecision Name} {W L Native C K : Type}
    `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state W Id)}.
  Variable api : expression_runtime W Id.
  Variable bodies : L -> expression_body Name Id.
  Variable tm : text_model W Id Id.
  Variable signature : W -> Id -> option (parameter_layout * list Id).
  Variable err : Id.
  Variable choose : Id -> list Id -> W -> destination (L + option keyword_shape) Native.
  Variable native : participant W Id Id (option Native) C K.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation frames := (frame_participant api bodies).
  Local Notation adapter := (keyword_participant tm signature err).
  Local Notation host := (participant_sum frames adapter).
  Local Notation services := (nested_member (right_member frames adapter)
      (python_member choose host native)).
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls api (call m)).
  Local Notation hold := (root γ).
  Local Notation refs := (positional_refs hold).
  Local Notation core := (graph_runtime heap γ id extra).
  Local Notation shared := (physical δ core).
  Local Notation linked := (call_spec m shared hold (stack_call p δ)).
  Local Notation body k := (body_spec m shared hold k (stack_body p δ k)).
  Local Notation ready key :=
    (stack_frame_ready actual (λ _, bodies key) m γ heap extra (inl key)).

  Hypothesis Hdefaults : defaults_live heap signature.
  Hypothesis Herr : ∀ w, live (heap w) err.
  Hypothesis Hraise : ∀ w, extra w None ==∗ extra w (Some err).

  (* An open proof for the frame and adapter cases together. The
     remaining participant supplies native methods and fallback.
     Frame readiness may use evidence from the current shared world. *)
  Theorem link_frame_services :
    (□ ∀ key f xs w, ⌜choose f xs w = PythonFrame (inl key)⌝ -∗
      hold f -∗ refs xs -∗ core w None -∗
      hold f ∗ refs xs ∗ core w None ∗ ⌜ready key f xs w⌝) -∗
    □ ∀ label, linked -∗ body (PythonFrame label).
  Proof.
    iIntros "#Hready !>" ([key|shape]) "#Hcalls".
    - iApply (member_frame_from_runtime api bodies host (left_member frames adapter)
        native m γ heap extra key δ with "[] Hcalls").
      by iApply "Hready".
    - by iApply (keyword_member_body tm signature err p services γ heap extra δ
        Hdefaults Herr Hraise shape with "Hcalls").
  Qed.

  Corollary link_ready_services :
    (∀ key f xs w, choose f xs w = PythonFrame (inl key) -> ready key f xs w) ->
    ⊢ □ ∀ label, linked -∗ body (PythonFrame label).
  Proof.
    intros Hready. iApply link_frame_services.
    iIntros "!>" (key f xs w Hsel) "Hf Hxs Hcore". iFrame. iPureIntro. by apply Hready.
  Qed.
End Link.
