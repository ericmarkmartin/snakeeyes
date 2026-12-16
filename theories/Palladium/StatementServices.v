From iris.base_logic.lib Require Import iprop ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership ContextScope.
From SnakeEyes.Palladium Require Import Expression ExpressionBoundary ExpressionFrame
  FrameProjection SortServices SortProjection SortLift PublicBinding SequentialWP Phases PhaseWP
  StatementSlots WithTailWP Statements StatementCheck StatementTyping StatementLink StatementProjection
  StatementRaise.

Section Requirements.
  Context `{EqDecision Name} {V W PublicSlot PrivateSlot : Type}
    `{Countable Id, !objectsG Σ Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : handler_stack Id -> expression_runtime W Id.
  Variable low : handler_stack Id -> expression_runtime V Id.
  Variable model : handler_stack Id -> context_model W Id PublicSlot Id.
  Variable actual : handler_stack Id -> context_model V Id PrivateSlot Id.
  Variable Hlink : scope_projection view valid steady high low model actual.
  Variable table : pools Id.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Variable private : V -> iProp Σ.
  Hypothesis Hkeep : ∀ v t, valid v -> valid t -> steady v t -> private v ==∗ private t.
  Local Notation visible t := (statement_services (high t) table γ heap extra).
  Local Notation concrete t := (statement_services (low t) table γ (λ z, heap (view z))
    (λ z, (extra (view z) ∗ private z)%I)).

  Lemma project_site_services s xs code v :
    valid v -> visible s xs code (view v) -> concrete s xs code v.
  Proof.
    intros Hv. apply (project_services view valid steady γ heap (private_roots (λ w _,extra w))
      (λ z _,private z) (λ z t _,Hkeep z t) (high s) (low s) _ _ SharedCalls _ _ _ Hv).
    apply shared_covered. exact (projects_frames _ _ _ _ _ _ _ Hlink s).
  Qed.

  Section Service.
  Variable spec : inactive_service W Id.
  Variable impl : inactive_service V Id.
  Hypothesis Hmissing : projects_answer view valid spec impl.
  (* Projection of completed calls alone cannot rule out a stuck
     binding when there is no active handler. *)
  Hypothesis Hready : ∀ v, valid v ->
    (∃ e t, spec (view v) e t) -> ∃ e u, impl v e u.
  Local Notation body_projects :=
    (project_statement_with _ _ _ _ _ _ _ Hlink table spec impl Hmissing).

  (* The private state can change across calls. To transfer the
     services for the rest of a suite, project the actual execution
     prefix, including any local assignment before an exception. *)
  Theorem project_statement_services_with s (names : list Name) source code xs v :
    length xs = length names -> check_statement table names source = Some code ->
    valid v ->
    statement_needs_with high model table (λ t, visible t) spec s names source code xs (view v) ->
    statement_needs_with low actual table (λ t, concrete t) impl s names source code xs v.
  Proof.
    revert s names code xs v. induction source as
      [result|operand name suite IHbody next IHnext|suite IHbody handler IHhandler|
       suite IHbody clause IHcleanup|] using Stmt.statement_cases; intros s names code xs v; intros Hlen Hcheck Hv Hneeded.
    - apply fmap_Some in Hcheck as (ops & Hcode & ->). by apply project_site_services.
    - apply check_manager_statement in Hcheck as (header & body & follow & -> & Hh & Hb & Hn).
      destruct Hneeded as [Hhead Hsuite]. split; first by apply project_site_services.
      intros saved x mid Hopen.
      destruct (projects_opening _ _ _ _ _ _ _ Hlink table s _ _ _ xs Hlen Hh
        _ _ _ Hv Hopen) as [Henter Hmid].
      have Hslots : length (x::xs) = length (name::names) by simpl; rewrite Hlen.
      destruct (Hsuite _ _ _ Henter) as [Hbody Htail].
      split; first by apply IHbody.
      intros ys reason u t Hwork Hleave.
      destruct (body_projects s _ _ _ _ Hslots Hb _ _ _ Hmid Hwork) as [Hr Hu].
      destruct (projects_exit _ _ _ _ _ _ _ Hlink s _ _ _ _ _ Hu Hleave) as [Hl Ht].
      have He : length ys = length (x::xs) := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hwork.
      exact (IHnext s _ _ _ _ (eq_trans He Hslots) Hn Ht (Htail _ _ _ _ Hr Hl)).
    - apply check_attempt in Hcheck as (body & recover & -> & Hb & Hr).
      destruct Hneeded as [Hbody Hhandler]. split; first by apply IHbody.
      intros ys e mid Hwork.
      destruct (body_projects s _ _ _ _ Hlen Hb _ _ _ Hv Hwork) as [Hstep Hmid].
      have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hwork.
      exact (IHhandler (push_frame (Some e) s) _ _ _ _ (eq_trans He Hlen)
        Hr Hmid (Hhandler _ _ _ Hstep)).
    - apply check_finally in Hcheck as (body & cleanup & -> & Hb & Hc).
      apply needs_finally_with in Hneeded as [Hbody Hcleanup].
      apply needs_finally_with. split; first by apply IHbody.
      intros ys prior mid Hwork.
      destruct (body_projects s _ _ _ _ Hlen Hb _ _ _ Hv Hwork) as [Hstep Hmid].
      have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hwork.
      exact (IHcleanup (exit_stack s prior) _ _ _ _ (eq_trans He Hlen)
        Hc Hmid (Hcleanup _ _ _ Hstep)).
    - injection Hcheck as <-. change (raise_ready spec s (view v)) in Hneeded.
      change (raise_ready impl s v).
      destruct (visible_handler s) as [e|] eqn:Hvis.
      + by apply (raise_active _ _ _ e).
      + rewrite /raise_ready /raise_error Hvis in Hneeded |- *. by apply Hready.
  Qed.
  End Service.

  Theorem project_statement_services s (names : list Name) source code xs v :
    length xs = length names -> check_statement table names source = Some code ->
    valid v ->
    statement_needs high model table (λ t, visible t) s names source code xs (view v) ->
    statement_needs low actual table (λ t, concrete t) s names source code xs v.
  Proof.
    apply (project_statement_services_with inactive_unavailable inactive_unavailable); first done.
    by intros u _ (e & t & []).
  Qed.
End Requirements.

Section Client.
  Context {Σ : gFunctors} {V W Id State : Type} `{!invGS Σ, !ghost_varG Σ State}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable public : local_effect W Id Id Id.
  Variable actual : local_effect V Id Id Id.
  Variable rt : V -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable fixed : iProp Σ.
  Variable δ : gname.
  Variable job : list Id -> sequential_job State (local_result Id Id Id).
  Local Notation visible := (public_state view valid rt).

  (* Hiding the private world does not change the code, the returned
     references, the active local vector or the pending identity. *)
  Theorem project_statement_wp xs w :
    projects_answer view valid (public xs) (actual xs) ->
    (∀ v, valid v -> view v = w -> ⊢ statement_spec rt hold fixed δ actual job xs v) ->
    ⊢ statement_spec visible hold fixed δ public job xs w.
  Proof.
    intros Hstep Hrun. iIntros "Hf Hxs Hr". iDestruct "Hr" as (v [<- Hv]) "Hr".
    iPoseProof (Hrun v Hv eq_refl with "Hf Hxs Hr") as "H".
    iApply (sequential_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (u Hout) "(Hf & Hy & Hret & Hr)".
    destruct (Hstep _ _ _ Hv Hout) as [Hpublic Hu].
    iExists (view u). iFrame "Hf Hy Hret". iSplit; first done. by iApply package_state.
  Qed.
End Client.
