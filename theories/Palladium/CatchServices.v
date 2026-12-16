From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Expression Statements StatementCheck StatementTyping
  StatementLink StatementProjection StatementServices StatementRaise StatementRaiseWP
  CatchDecision CatchJobs CatchSlot CatchSource CatchTyping CatchOverlay CatchProjection.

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
  Local Notation project_body :=
    (project_statement_with _ _ _ _ _ _ _ Hlink table spec impl Hmissing).
  Local Notation project_guard := (projects_result _ _ _ _ _ _ _ Hlink table).
  Variable s : handler_stack Id.
  Variable names : list Name.
  Local Notation active e := (push_frame (Some e) s).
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

  (* Preserve the reachability condition at every handler. In particular
     progress for invalid-target errors is needed only after a successful
     guard, and later guards are checked only on nonmatching paths. *)
  Lemma project_clause_services e cases code xs v :
    length xs = length names -> check_clauses table names cases = Some code ->
    valid v ->
    clauses_need high model table visible spec public s names e cases code xs (view v) ->
    clauses_need low actual table concrete impl private_policy s names e cases code xs v.
  Proof.
    intros Hlen. revert code v. induction cases as [g target suite rest IH|suite|];
      intros code v Hcheck Hv Hneeded.
    - apply check_guard in Hcheck as (ops & body & tail & -> & _ & Hg & Hb & Htail).
      destruct Hneeded as (Hexpr & Hready' & Hyes & Hno).
      have Htest := project_catch_test _ _ _ _ _ _ _ Hlink table public private_policy
        Hdecision s names e g ops xs Hlen Hg.
      split; first exact (project_site_services _ _ _ _ _ _ _ Hlink table γ heap extra
        private Hkeep _ _ _ _ Hv Hexpr).
      split.
      + intros x u Htarget.
        destruct (project_guard (active e) names _ _ xs Hlen Hg _ _ _ Hv Htarget) as [Hok Hu].
        exact (Hmatch (active e) e x u Hu (Hready' _ _ Hok)).
      + split; intros u Hrun; destruct (Htest _ _ _ Hv Hrun) as [Hok Hu].
        * exact (lift (active e) _ _ _ _ u (arm_length target _ _ _ Hlen) Hb Hu (Hyes _ Hok)).
        * exact (IH tail u Htail Hu (Hno _ Hok)).
    - apply fmap_Some in Hcheck as (body & Hb & ->).
      exact (lift (active e) names _ _ xs v Hlen Hb Hv Hneeded).
    - by injection Hcheck as <-.
  Qed.

  Theorem project_try_services source code xs v :
    check_try table names (length xs) source = Some code -> valid v ->
    try_needs high model table visible spec public s names source code xs (view v) ->
    try_needs low actual table concrete impl private_policy s names source code xs v.
  Proof.
    intros Hcheck Hv [Hbody Hrest]. apply check_try_valid in Hcheck as [Hp Hc].
    apply parameters_valid in Hp as (_ & Hlen & Hb).
    split; first exact (lift s names _ _ xs v Hlen Hb Hv Hbody).
    intros ys e u Hwork.
    destruct (project_body s names _ _ xs Hlen Hb _ _ _ Hv Hwork) as [Hok Hu].
    have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hwork.
    exact (project_clause_services e _ _ _ _ (eq_trans He Hlen) Hc Hu (Hrest _ _ _ Hok)).
  Qed.
End Requirements.

Lemma overlay_invalid_control {V W : Type} `{Countable Id, !objectsG Σ Id}
    (view : V -> W) steady γ heap extra (private : V -> iProp Σ)
    (p : catch_policy W Id) e x :
  (∀ v t, steady v t -> private v ==∗ private t) ->
  inactive_control γ heap extra (invalid_target p e x) -∗
  inactive_control γ (λ v, heap (view v)) (λ v, extra (view v) ∗ private v)%I
    (invalid_target (overlay_policy view steady p) e x).
Proof.
  intros Hkeep. iIntros "#Herror !>" (v r t [Hr Hs]) "Hg [He Hp]".
  iMod ("Herror" with "[] Hg He") as "[Hg He]"; first done.
  iMod (Hkeep v t Hs with "Hp") as "Hp". by iFrame.
Qed.
