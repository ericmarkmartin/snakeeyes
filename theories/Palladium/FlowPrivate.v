From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop CallStack
  Participants CallExecution.
From SnakeEyes.Iris Require Import Ownership Size Interop.
From SnakeEyes.Palladium Require Import Language Binding Expression ExpressionBoundary
  FrameSteps FrameProjection SortServices StackWP ParticipantSum Flow FlowControl FlowBody
  FlowProjection.

Section Extension.
  Context `{EqDecision Name} {W V L F N A B C K G M D E P Q : Type}
    `{Countable Id, !objectsG Σ Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.
  Variable boolean : Id -> option bool.
  Variable bodies : L -> Flow.routine Name Id.
  Variable old_host : participant W Id Id F A B.
  Variable old_choose : Id -> list Id -> W -> destination F N.
  Variable old_native : participant W Id Id (option N) C K.
  Variable host : participant V Id Id G D E.
  Variable choose : Id -> list Id -> V -> destination G M.
  Variable native : participant V Id Id (option M) P Q.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> option Id -> iProp Σ.
  Variable private : V -> option Id -> iProp Σ.
  Local Notation graph := (λ v, heap (view v)).
  Local Notation resources := (λ v e, (extra (view v) e ∗ private v e)%I).
  Local Notation original := (stack_semantics (mixed old_choose old_host old_native)).
  Local Notation p := (mixed choose host native).
  Local Notation m := (stack_semantics p).
  Local Notation source := (replace_calls high (call original)).
  Local Notation target := (replace_calls low (call m)).
  Local Notation before k :=
    (flow_ready high boolean bodies old_host old_choose old_native k γ heap extra).
  Local Notation after k :=
    (flow_ready low boolean bodies host choose native k γ graph resources).

  Hypothesis Hprivate : ∀ v t e, valid v -> valid t -> steady v t ->
    private v None ==∗ private t e.

  Lemma project_flow_ready key xs v :
    valid v ->
    (∀ path, lower_routine (bodies key) xs = Some path ->
      projects_routes view valid steady source target (Flow.table (bodies key))
        boolean SharedCalls path (ExpressionFrame.body_inputs xs) v) ->
    before key xs (view v) -> after key xs v.
  Proof.
    intros Hv Hcover (path & Hcheck & Hlive & Hservices).
    exists path. split; first done. split; first done.
    apply FlowCheck.object_flow_iff in Hcheck as [Hlower _].
    exact (project_route_services _ _ _ _ _ _ _ _ _ _ (private_roots extra) private
      path _ v Hprivate Hv (Hcover _ Hlower) Hservices).
  Qed.

  Context `{!invGS Σ, !ghost_varG Σ (machine_state V Id)}.
  Variable member : participant_embedding (flow_participant low boolean bodies) host.
  Variable δ : gname.
  Local Notation runtime := (physical δ (graph_runtime graph γ id resources)).
  Local Notation linked := (call_spec m runtime (root γ) (stack_call p δ)).

  (* Extract validity from the binding at entry. The result type and
     test identities follow the public proof, including after reentry. *)
  Theorem private_flow_body key :
    let label := PythonFrame (Native:=M) (member_label member key) in
    frame_projection view valid steady source target ->
    (∀ v, private v None -∗ ⌜valid v⌝) ->
    (∀ f xs v, choose f xs v = label -> valid v -> before key xs (view v)) ->
    linked -∗ body_spec m runtime (root γ) label (stack_body p δ label).
  Proof.
    intros label Hproject Hvalid Hready. iIntros "Hcalls".
    iApply (flow_from_runtime low boolean bodies host member choose native
      key γ graph resources δ with "[] Hcalls").
    iIntros "!>" (f xs v Hsel) "Hf Hxs [Hs [He Hp]]".
    iDestruct (Hvalid with "Hp") as %Hv. iFrame. iPureIntro.
    apply (project_flow_ready _ _ _ Hv); last by eapply Hready.
    intros. by apply routes_covered.
  Qed.
End Extension.
