From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression Statements StatementCheck StatementTyping
  StatementLink StatementProjection StatementServices StatementRaise StatementRaiseWP
  CatchDecision CatchJobs CatchSlot CatchSource CatchTyping CatchOverlay CatchProjection
  NestedCatch NestedCatchWP NestedCatchProjection.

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
  Variable spec : inactive_service W Id.
  Variable impl : inactive_service V Id.
  Hypothesis Hmissing : projects_answer view valid spec impl.
  Variable public : handler_stack Id -> catch_policy W Id.
  Variable private_policy : handler_stack Id -> catch_policy V Id.
  Hypothesis Hdecision : ∀ s e x, projects_answer view valid
    (decide_catch (public s) e x) (decide_catch (private_policy s) e x).
  Variable s : handler_stack Id.
  Variable names : list Name.
  Variable γ : object_names.
  Variable heap : W -> object_heap Id.
  Variable extra : W -> iProp Σ.
  Variable private : V -> iProp Σ.
  Hypothesis Hkeep : ∀ v t, valid v -> valid t -> steady v t -> private v ==∗ private t.
  Hypothesis Hready : ∀ v, valid v ->
    (∃ e t, spec (view v) e t) -> ∃ e u, impl v e u.
  Hypothesis Hmatch : ∀ h e x v, valid v ->
    match_ready (public h) e x (view v) -> match_ready (private_policy h) e x v.
  Local Notation visible := (λ t, statement_services (high t) table γ heap extra).
  Local Notation concrete := (λ t, statement_services (low t) table γ (λ z, heap (view z))
    (λ z, (extra (view z) ∗ private z)%I)).
  Local Notation lift := (project_statement_services_with _ _ _ _ _ _ _ Hlink table
    γ heap extra private Hkeep spec impl Hmissing Hready).

  Theorem project_suite_services source code xs v :
    lower_suite table names (length xs) source = Some code -> valid v ->
    suite_needs high model table visible spec public s names source code xs (view v) ->
    suite_needs low actual table concrete impl private_policy s names source code xs v.
  Proof.
    intros Hcheck Hv Hneed. apply lower_suite_valid in Hcheck as (_ & Hlen & Hcheck).
    pose proof (proj1 (nested_projection _ _ _ _ _ _ _ Hlink table spec impl Hmissing
      public private_policy Hdecision) source s names code xs Hlen Hcheck) as [_ L].
    apply (L visible concrete); try done. constructor.
    - exact (project_site_services _ _ _ _ _ _ _ Hlink table γ heap extra private Hkeep).
    - exact lift.
    - exact Hmatch.
  Qed.
End Requirements.
