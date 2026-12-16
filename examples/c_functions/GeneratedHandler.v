From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From caesium Require Import notation.
From SnakeEyes.Runtime Require Import Objects Result Effects Interop NativeExamples CallExecution
  Attributes ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership RootList Size Interop ExceptionStack.
From SnakeEyes.Palladium Require Import Language Binding StackWP Expression ExpressionFrame
  FrameControl FrameSteps FrameProducts ManagerSimulation ManagerStack ManagerSimple ManagerAssets ManagerProjection
  Phases PhaseWP PublicBinding Segment InlineExpression StatementSlots Statements ManagerJobs WithTailRuns WithTailWP
  StatementLink StatementProjection StatementServices StatementRaise StatementRaiseWP CatchDecision
  CatchSource CatchTyping CatchStack CatchOverlay CatchProjection CatchServices CatchLink.
From SnakeEyes.CAPI Require Import NativeMachine NativeHistory.
From SnakeEyes.Examples.CFunctions Require Import CallbackBridge CallbackProjection CallbackGraph
  ServiceCallbacks.

(* Verify statements against a registry of Python and native methods
   by projecting completed calls. The service for unknown destinations
   may depend on the handled stack and update the public world. *)
Section Project.
  Context `{EqDecision Name} {W Slot Frame Aux : Type} `{Countable Id}.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable fallback : handler_stack Id -> positional W Id Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Variable config : manager_services W Id Slot.
  Hypothesis Harity : ∀ f xs w k, select_entry f xs w = NativeEntry k -> ∃ x, xs = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.
  Local Notation world := ((W * Aux) * state)%type.
  Local Notation overlay := (overlay_manager (V:=world) erase service_fixed config).
  Local Notation high := (λ t, abstract_methods select_entry api bodies (fallback t)).
  Local Notation low := (λ t, generated_methods select_entry api bodies (fallback t) ptr syms retain).
  Local Notation exec program t := (call (stack_semantics (program t))).

  Lemma generated_statement_calls t f xs (v : world) r u :
    installed syms v -> exec low t f xs v r u ->
    exec high t f xs (erase v) r (erase u) ∧ stable v u.
  Proof.
    intros Hv Hr. exact (project_calls select_entry api bodies (fallback t)
      ptr syms retain Harity Hretain _ _ _ _ _ Hr Hv).
  Qed.

  Theorem generated_scope :
    scope_projection erase (installed syms) (λ v t : world, v.1.2 = t.1.2 ∧ v.2 = t.2)
      (λ t, replace_calls api (exec high t))
      (λ t, replace_calls (extended_api api) (exec low t))
      (λ t, stack_context high t config) (λ t, stack_context low t overlay).
  Proof.
    constructor.
    - intros t. apply projection_double.
      + by intros a b _ Hab; rewrite /installed Hab.
      + intros f xs v r u Hr Hv.
        destruct (generated_statement_calls _ _ _ _ _ _ Hv Hr) as [Hcall Hstable].
        split; first done. by eapply stable_table.
    - intros t x v r u Hv Hr.
      enough (enter_context (stack_context high t config) x (erase v) r (erase u) ∧ stable v u) as Hentry.
      { destruct Hentry as [? Hstable]. split; first done. by eapply stable_table. }
      eapply (project_enter_context erase service_fixed (installed syms) stable
        config high low t); try eassumption.
      + intros. apply preserved_refl.
      + intros. by eapply preserved_trans.
      + apply stable_table.
      + apply fixed_stable.
      + apply generated_statement_calls.
    - intros t saved reason v r u Hv Hr.
      enough (leave_context (stack_context high t config) saved reason
          (erase v) r (erase u) ∧ stable v u) as Hexit.
      { destruct Hexit as [? Hstable]. split; first done. by eapply stable_table. }
      eapply (project_leave_context erase service_fixed (installed syms) stable
        config high low t); try eassumption.
      + intros. apply preserved_refl.
      + intros. by eapply preserved_trans.
      + apply fixed_stable.
      + apply generated_statement_calls.
  Qed.
End Project.

(* Keep the Python handler program and public heap independent of
   the underlying C state and any bookkeeping at the imports. An
   installation supplies the linked call specification for each
   dynamic handler stack, including nested Python method bodies. *)
Section Handler.
  Context `{EqDecision Name} {W Frame Slot Aux : Type} `{Countable Id}.
  Local Notation V := ((W * Aux) * state)%type.
  Variable select_entry : Id -> list Id -> W -> destination Frame callback.
  Variable api : expression_runtime W Id.
  Variable bodies : Frame -> expression_body Name Id.
  Variable fallback : handler_stack Id -> positional W Id Id.
  Variable ptr : pointers Id.
  Variable syms : symbols.
  Variable retain : Id -> W * Aux -> W * Aux.
  Variable config : manager_services W Id Slot.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable table : pools Id.
  Variable names : list Name.
  Variable source : Catch.statement Name.
  Variable code : Catch.code.
  Variable xs : list Id.
  Hypothesis Harity : ∀ f ys u k, select_entry f ys u = NativeEntry k -> ∃ x, ys = [x].
  Hypothesis Hretain : ∀ x w, (retain x w).1 = w.1.
  Hypothesis Hcheck : check_try table names (length xs) source = Some code.

  Local Notation high := (λ t, abstract_methods select_entry api bodies (fallback t)).
  Local Notation low := (λ t, generated_methods select_entry api bodies (fallback t) ptr syms retain).
  Local Notation invoke p t := (call (stack_semantics (p t))).
  Local Notation lifted := (extended_api (Aux:=Aux) api).
  Local Notation base := (λ t, replace_calls api (invoke high t)).
  Local Notation ctx := (λ t, stack_context high t config).
  Local Notation config' := (overlay_manager (V:=V) erase service_fixed config).
  Local Notation policy' := (λ t, overlay_policy (V:=V) erase service_fixed (policy t)).
  Local Notation actual := (λ t, replace_calls lifted (invoke low t)).
  Local Notation ctx' := (λ t, stack_context low t config').
  Local Notation public := (try_effect base ctx table inactive_unavailable policy s names source).
  Local Notation concrete := (try_effect actual ctx' table inactive_unavailable policy' s names source).
  Local Notation job := (catch_stack low s config' id table inactive_unavailable policy' code).
  Local Notation projection := (generated_scope select_entry api bodies fallback
    ptr syms retain config Harity Hretain).
  Local Notation choose := (method_select (Aux:=Aux) select_entry).
  Local Notation python := (frame_participant lifted bodies).
  Local Notation segment := (single_segment lifted bodies).
  Local Notation native := (λ t, methods ptr syms retain (extended_fallback (Aux:=Aux) (fallback t))).

  Theorem generated_handler_runs v :
    job_effect (job xs) v None (concrete xs v) local_pending.
  Proof.
    exact (stack_try_exact low s config' choose lifted python segment native table
      inactive_unavailable policy' names source code xs v (frame_returns _ _) (λ _,eq_refl) Hcheck).
  Qed.

  Lemma generated_decision t e x :
    projects_answer erase (installed syms) (decide_catch (policy t) e x)
      (decide_catch (policy' t) e x).
  Proof.
    apply project_decision. intros v u Hlink Hfixed.
    exact (stable_table syms _ _ Hlink (fixed_stable _ _ Hfixed)).
  Qed.

  Theorem generated_handler_projects :
    projects_answer erase (installed syms) (public xs) (concrete xs).
  Proof.
    exact (project_try _ _ _ _ _ _ _ projection table inactive_unavailable
      inactive_unavailable ltac:(by intros v z t Hv []) policy policy' generated_decision
      s names source code xs Hcheck).
  Qed.

  Context `{!objectsG Σ Id, !ghost_mapG Σ nat (handler_stack Id),
    !invGS Σ, !ghost_varG Σ (machine_state V Id)}.
  Variable γ : object_names.
  Variable η δ : gname.
  Variable identity : Id.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Local Notation lower := (method_heap (Aux:=Aux) heap).
  Local Notation resources := (method_resources (Aux:=Aux) syms (λ w (_ : option Id),extra w)).
  Local Notation rt := (managed_runtime γ η δ lower (λ v,resources v None) s).
  Local Notation visible := (public_state erase (installed syms) rt).
  Local Notation fixed := (list_roots γ (fixed_slots identity table)).
  Local Notation core := (graph_runtime lower γ id resources).
  Local Notation ready := (try_needs base ctx table
    (λ t, statement_services (base t) table γ heap extra)
    inactive_unavailable policy s names source code xs).

  Hypothesis Hargs : ∀ t, exit_inputs_ready heap (ctx t) (none_value config).
  Hypothesis Hgraph : graph (special_methods config) = heap.
  Hypothesis Hdirect : no_binding_needed config.
  Hypothesis Hmissing : ∀ which x w, live (heap w) (missing_error config which x w).
  Hypothesis Htest : verdict_ready config heap.
  Hypothesis Hinvalid : ∀ e x, ⊢ inactive_control γ heap extra
    (invalid_target (policy (push_frame (Some e) s)) e x).
  Hypothesis Hcalls : ∀ t, ⊢ call_spec (stack_semantics (low t)) (physical δ core)
    (root γ) (stack_call (low t) δ).

  Lemma generated_handler_ready v :
    installed syms v -> ready (erase v) ->
    try_needs actual ctx' table
      (λ t, statement_services (actual t) table γ lower (λ a,resources a None))
      inactive_unavailable policy' s names source code xs v.
  Proof.
    intros Hv Hready.
    refine (project_try_services _ _ _ _ _ _ _ projection table inactive_unavailable
        inactive_unavailable ltac:(by intros a e u _ []) policy policy' generated_decision
        s names γ heap extra (λ z,⌜installed syms z⌝%I) _ _ _ source code xs v Hcheck Hv Hready).
    - by intros a b _ Hb _; iIntros "_"; iModIntro.
    - by intros z _ (e & t & []).
    - intros t e x z _. apply overlay_match_ready. intros u. by exists (service_update z u).
  Qed.

  Theorem generated_handler_wp v :
    installed syms v -> ready (erase v) ->
    ⊢ statement_spec rt (root γ) fixed δ concrete job xs v.
  Proof.
    intros Hv Hready. iIntros "Hf Hxs Hw".
    iApply (link_direct_try low s config' choose lifted python segment native table
      identity γ η δ lower (λ a,resources a None) names source code xs v
      inactive_unavailable policy' with "[] [] [] Hf Hxs Hw").
    - apply frame_returns.
    - done.
    - exact Hcheck.
    - by apply generated_handler_ready.
    - intros t u r Hr. rewrite (overlay_arguments erase service_fixed config high low).
      exact (Hargs t (erase u) r Hr).
    - cbn [overlay_manager special_methods overlay_method_table graph]. by rewrite Hgraph.
    - by apply overlay_direct.
    - intros which x a. apply Hmissing.
    - apply (overlay_verdict erase service_fixed _ heap); last done.
      + by intros.
      + intros [[u l] σ] [[w k] τ] [Hl Hσ] Hw'.
        cbn [fst snd erase] in *. by subst.
    - iApply no_inactive_control.
    - iIntros "!>" (e x).
      iApply (overlay_invalid_control erase service_fixed γ heap extra (λ z, ⌜installed syms z⌝%I)
        (policy (push_frame (Some e) s)) e x).
      + intros a b Hfixed. iIntros "%Ha". iModIntro. iPureIntro.
        exact (stable_table syms _ _ Ha (fixed_stable _ _ Hfixed)).
      + iApply Hinvalid.
    - iIntros "!>" (t). iApply Hcalls.
  Qed.

  Theorem generated_public_handler w :
    ready w -> ⊢ statement_spec visible (root γ) fixed δ public job xs w.
  Proof.
    intros Hready. apply (project_statement_wp erase (installed syms) _ concrete rt).
    - apply generated_handler_projects.
    - intros v Hv Hw. apply generated_handler_wp; first done. by rewrite Hw.
  Qed.
End Handler.
