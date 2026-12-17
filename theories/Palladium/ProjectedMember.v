From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionFrame
  FrameControl FrameSteps FrameBody FrameProjection FrameLift FrameMemberWP
  ExpressionBoundary StackWP ParticipantSum MemberReadiness.

Section Projection.
  Context `{EqDecision Name} {W V L Frame Original Other Native A B C K : Type}
    `{Countable Id, !objectsG Σ Id, !invGS Σ, !ghost_varG Σ (machine_state V Id)}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.
  Variable bodies : L -> expression_body Name Id.
  Variable original : call_semantics W Id Id Original Other.
  Variable host : participant V Id Id Frame A B.
  Variable member : participant_embedding (frame_participant low bodies) host.
  Variable choose : Id -> list Id -> V -> destination Frame Native.
  Variable native : participant V Id Id (option Native) C K.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable private : V -> option Id -> iProp Σ.
  Variable δ : gname.
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation actual := (replace_calls low (call m)).
  Local Notation graph := (λ v, heap (view v)).
  Local Notation resources := (λ v e, (extra (view v) e ∗ private v e)%I).
  Local Notation shared := (physical δ (graph_runtime graph γ id resources)).

  (* A registered expression body may be just one component of either
     roster. Its public proof can be reused across changes to the other
     components, including their private state. The selected label in
     the original registry need not coincide with the installed one. *)
  Theorem project_open_member key old :
    let label := PythonFrame (member_label member key) in
    frame_projection view valid steady high actual ->
    (∀ v, private v None -∗ ⌜valid v⌝) ->
    (∀ v t e, valid v -> valid t -> steady v t -> private v None ==∗ private t e) ->
    (∀ f xs v, choose f xs v = label -> valid v ->
        stack_frame_ready high (λ _, bodies key) original γ heap extra old f xs (view v)) ->
    call_spec m shared (root γ) (stack_call p δ) -∗
    body_spec m shared (root γ) label (stack_body p δ label).
  Proof.
    intros label Hprojection Hvalid Hprivate Hready.
    iIntros "Hcalls".
    iApply (member_frame_from_runtime low bodies host member native m γ graph
      resources key δ with "[] Hcalls").
    iIntros "!>" (f xs v Hsel) "Hf Hxs [Hs [He Hp]]".
    iDestruct (Hvalid with "Hp") as %Hv. iFrame. iPureIntro.
    destruct (Hready _ _ _ Hsel Hv) as (code & Hcode & Hlive & Htyped).
    eapply (install_member_frame low bodies host member choose native γ graph resources key f xs v code _ Hcode Hlive).
    - exact (lift_frame_typed view valid steady γ heap (private_roots extra) private Hprivate
        high actual Hprojection _ _ _ _ _ _ Hv Htyped).
    - intros r t [(out & -> & Hout) Hvalid']. destruct out as [x|e]; [by exists x|done].
  Qed.
End Projection.
