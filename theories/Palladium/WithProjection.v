From iris.base_logic.lib Require Import iprop ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ContextManager.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression ExpressionEval ExpressionMachine ExpressionEffects
  ExpressionRuns ExpressionFrame ExpressionLower ExpressionBoundary FrameProjection
  SortServices SortProjection SortLift FlowProjection SegmentEffect WithSource WithCheck WithTyping
  WithWP PublicBinding SequentialWP Phases PhaseWP.

(* The actual runtime may add private state to each world. Keep it
   through ordinary operations and allow nested calls, entry and
   cleanup to return different private state satisfying [valid]. *)
Section Projection.
  Context `{EqDecision Name} {W V Slot : Type} `{Countable Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : expression_runtime W Id.
  Variable low : expression_runtime V Id.
  Hypothesis Hframe : frame_projection view valid steady high low.

  Lemma project_object_expression table locals (stmt : Expr.statement Name) code v out t :
    lower_return (frame_layout table locals) stmt = Some code ->
    valid v -> object_expression low table locals stmt v out t ->
    object_expression high table locals stmt (view v) out (view t) ∧ valid t.
  Proof.
    intros Hlower Hv. rewrite /object_expression
      (lower_return_possible low _ _ _ _ Hlower) (lower_return_possible high _ _ _ _ Hlower).
    have Hcode : projects_code view valid steady high low table locals.*2 SharedCalls [] code v.
    { by apply shared_covered. }
    have Hseg := project_segment _ _ _ _ _ _ SharedCalls _ _ _
      (tagged_exit ObjectValue out) t Hv Hcode.
    by destruct out.
  Qed.

  Variable model : context_model W Id Slot Id.
  Variable actual : context_model V Id Slot Id.
  Variable source : with_return Name Id.
  Variable xs : list Id.
  Variable code : with_code.
  Hypothesis Hcheck : emit_with source (length xs) = Some code.
  Hypothesis Henter : ∀ x v r t, valid v -> enter_context actual x v r t ->
    enter_context model x (view v) r (view t) ∧ valid t.
  Hypothesis Hleave : ∀ saved (reason : api_result Id Id) v out t, valid v ->
    leave_context actual saved reason v out t ->
    leave_context model saved reason (view v) out (view t) ∧ valid t.

  Theorem project_with v out t :
    valid v -> evaluate_with low source xs actual v out t ->
    evaluate_with high source xs model (view v) out (view t) ∧ valid t.
  Proof.
    destruct (proj1 (emit_with_valid source xs code) Hcheck) as (_ & _ & _ & Hacq & Hsuite).
    intros Hv (r & mid & Hhead & Hnext).
    destruct (project_object_expression _ _ _ _ _ _ _ Hacq Hv Hhead) as [Hhead' Hmid].
    destruct r as [x|e]; last first.
    { destruct Hnext as [-> ->]. split; last done. by exists (Raised e),(view mid). }
    destruct Hnext as [e u H1|saved y z reason n answer u H1 H2 H3];
      destruct (Henter _ _ _ _ Hmid H1) as [Hentry Hafter].
    - split; last done. exists (Returned x),(view mid). split; first done. by constructor.
    - destruct (project_object_expression _ (with_locals source xs y) _ _ _ _ _
        Hsuite Hafter H2) as [Hbody Hn].
      destruct (Hleave _ _ _ _ _ Hn H3) as [Hexit Hu].
      split; last done. exists (Returned x),(view mid). split; first done.
      eapply (RunBody _ _ _ _ saved y (view z) reason (view n)); done.
  Qed.

  Context `{!objectsG Σ Id}.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Variable private : V -> iProp Σ.

  (* Entry is allowed to establish new facts used by the suite.
     No proof about an unreachable suite or a particular exit
     outcome is needed to transfer its operation requirements. *)
  Theorem project_with_services v :
    (∀ v t, valid v -> valid t -> steady v t -> private v ==∗ private t) ->
    valid v -> with_services high model source xs code γ heap extra (view v) ->
    with_services low actual source xs code γ (λ t, heap (view t))
      (λ t, (extra (view t) ∗ private t)%I) v.
  Proof.
    intros Hp Hv [Hhead Hsuite].
    split.
    - apply (project_services view valid steady γ heap (private_roots (λ w _,extra w))
        (λ z _,private z) (λ z t _,Hp z t) high low _ _ SharedCalls _ _ _ Hv); last done. by apply shared_covered.
    - intros x mid saved a u Hacq Hentry.
      destruct (proj1 (emit_with_valid source xs code) Hcheck) as (_ & _ & _ & Hlower & _).
      destruct (project_object_expression _ _ _ _ _ _ _ Hlower Hv Hacq) as [Hacq' Hmid].
      destruct (Henter _ _ _ _ Hmid Hentry) as [Hentry' Hu].
      apply (project_services view valid steady γ heap (private_roots (λ w _,extra w))
        (λ z _,private z) (λ z t _,Hp z t) high low _ _ SharedCalls _ _ _ Hu); first by apply shared_covered.
      by eapply Hsuite.
  Qed.
End Projection.

(* After hiding all private state the same job can be used with
   the public postcondition. Restoring the entire local context is
   separate from transferring any object returned to the caller. *)
Section Client.
  Context {Σ : gFunctors} {V W Id State : Type} `{!invGS Σ, !ghost_varG Σ State}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable public : effect W (completion Id) Id.
  Variable actual : effect V (completion Id) Id.
  Variable rt : V -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable locals : iProp Σ.
  Variable δ : gname.
  Variable job : sequential_job State (api_result (completion Id) Id).
  Local Notation visible := (public_state view valid rt).

  Theorem project_with_wp w :
    (∀ v out u, valid v -> actual v out u -> public (view v) out (view u) ∧ valid u) ->
    (∀ v, valid v -> locals -∗ rt v None -∗
      job_wp δ job (with_post rt hold locals actual v)) ->
    locals -∗ visible w None -∗ job_wp δ job (with_post visible hold locals public w).
  Proof.
    intros Hstep Hrun. iIntros "Hl Hr". iDestruct "Hr" as (v [<- Hv]) "Hr".
    iPoseProof (Hrun v Hv with "Hl Hr") as "H".
    iApply (sequential_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (u Hout) "(Hl & Hret & Hr)".
    destruct (Hstep _ _ _ Hv Hout) as [Hpublic Hu].
    iExists (view u). iFrame "Hl Hret". iSplit; first done. by iApply package_state.
  Qed.
End Client.
