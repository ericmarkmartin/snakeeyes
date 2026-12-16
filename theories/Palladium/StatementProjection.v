From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import ContextScope.
From SnakeEyes.Palladium Require Import Expression FrameProjection WithProjection
  StatementSlots WithTail Statements StatementCheck StatementRecovery StatementRaise.

(* One direction is sufficient. A binding may implement fewer
   outcomes than the specification. Its safety and any concrete
   terminating runs have to be proved separately. *)
Definition projects_answer {V W R} (view : V -> W) (valid : V -> Prop)
    (spec : W -> R -> W -> Prop) (impl : V -> R -> V -> Prop) :=
  ∀ v r t, valid v -> impl v r t -> spec (view v) r (view t) ∧ valid t.

Lemma project_chain {V W A B E} (view : V -> W) valid
    (start : effect W A E) (next : A -> effect W B E) (first : effect V A E)
    (then_do : A -> effect V B E) :
  projects_answer view valid start first ->
  (∀ x, projects_answer view valid (next x) (then_do x)) ->
  projects_answer view valid (chain start next) (chain first then_do).
Proof.
  intros Hfirst Hnext v r t Hv (a & mid & Hrun & Htail).
  destruct (Hfirst _ _ _ Hv Hrun) as [Hok Hmid].
  destruct a as [x|e]; last first.
  { destruct Htail as [-> ->]. split; last done. by exists (Raised e),(view mid). }
  destruct (Hnext _ _ _ _ Hmid Htail) as [Hout Ht].
  split; last done. by exists (Returned x),(view mid).
Qed.

Section Projection.
  Context {V W PublicSlot PrivateSlot : Type} `{Countable Id}.
  Variable view : V -> W.
  Variable valid : V -> Prop.
  Variable steady : V -> V -> Prop.
  Variable high : handler_stack Id -> expression_runtime W Id.
  Variable low : handler_stack Id -> expression_runtime V Id.
  Variable model : handler_stack Id -> context_model W Id PublicSlot Id.
  Variable actual : handler_stack Id -> context_model V Id PrivateSlot Id.
  Local Notation projects := (projects_answer view valid).

  (* A manager's entry and exit may make calls and mutate private
     state. Only the invariant needs to be restored at those points.
     The same evidence is available at every handled stack. *)
  Record scope_projection := ScopeProjection {
    projects_frames : ∀ s, frame_projection view valid steady (high s) (low s);
    projects_entry : ∀ s x, projects (enter_context (model s) x) (enter_context (actual s) x);
    projects_exit : ∀ s saved (reason : api_result Id Id),
      projects (leave_context (model s) saved reason) (leave_context (actual s) saved reason)
  }.

  Variable Hlink : scope_projection.
  Context `{EqDecision Name}.
  Variable table : pools Id.
  Section Service.
  Variable spec : inactive_service W Id.
  Variable impl : inactive_service V Id.
  Hypothesis Hmissing : projects spec impl.
  Local Notation public := (evaluate_statement_with high model table spec).
  Local Notation private := (evaluate_statement_with low actual table impl).
  Local Notation expression api s := (statement_expression (api s) table).

  Lemma projects_result s (names : list Name) result code xs :
    length xs = length names -> object_code table names result = Some code ->
    projects (expression high s names result xs) (expression low s names result xs).
  Proof.
    intros Hlen Hcheck.
    destruct (object_code_valid _ _ _ _ xs Hlen Hcheck) as (_ & Hlower & _).
    intros v r t. exact (project_object_expression _ _ _ _ _ (projects_frames Hlink s)
      _ _ _ code v r t Hlower).
  Qed.

  Lemma projects_opening s (names : list Name) operand code xs :
    length xs = length names -> object_code table names (Expr.Return operand) = Some code ->
    projects
      (chain (expression high s names (Expr.Return operand) xs) (enter_context (model s)))
      (chain (expression low s names (Expr.Return operand) xs) (enter_context (actual s))).
  Proof.
    intros Hlen Hcheck. apply project_chain.
    - exact (projects_result s _ _ _ _ Hlen Hcheck).
    - exact (projects_entry Hlink s).
  Qed.

  (* Both the result and the updated local vector are preserved.
     In particular a handler or a suppression continuation resumes
     with the local vector from the concrete exceptional completion. *)
  Theorem project_statement_with s (names : list Name) source code xs :
    length xs = length names -> check_statement table names source = Some code ->
    projects (public s names source xs) (private s names source xs).
  Proof.
    revert s names code xs. induction source as
      [result|operand name suite IHbody next IHnext|suite IHbody handler IHhandler|
       suite IHbody clause IHcleanup|] using Stmt.statement_cases; intros s names code xs; intros Hlen Hcheck v out t Hv Hrun.
    - apply fmap_Some in Hcheck as (ops & Hcode & ->). destruct Hrun as [Hxs Hanswer].
      destruct (projects_result s _ _ _ xs Hlen Hcode _ _ _ Hv Hanswer) as [Hok Ht].
      by split.
    - apply check_manager_statement in Hcheck as (header & body & follow & -> & Hh & Hb & Hn).
      destruct Hrun as (setup & mid & Hop & Htail).
      destruct (projects_opening s _ _ _ xs Hlen Hh _ _ _ Hv Hop) as [Hopen Hmid].
      destruct setup as [[saved x]|e]; last first.
      { destruct Htail as [-> ->]. split; last done. by exists (Raised e),(view mid). }
      destruct Htail as (ys & reason & u & answer & z & current & Hwork & Hexit & Hnext & ->).
      have Hslots : length (x::xs) = length (name::names) by simpl; rewrite Hlen.
      destruct (IHbody s _ _ _ Hslots Hb _ _ _ Hmid Hwork) as [Hbody Hu].
      destruct (projects_exit Hlink s _ _ _ _ _ Hu Hexit) as [Hleave Hz].
      have Hrest : after_leave (public s (name::names) next) ys answer
          (view z) current (view t) ∧ valid t.
      { destruct answer as [[a|]|e]; try by destruct Hnext as [-> ->].
        have He : length ys = length (x::xs) := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hwork.
        exact (IHnext s _ _ ys (eq_trans He Hslots) Hn _ _ _ Hz Hnext). }
      destruct Hrest as [Hcontinue Ht]. split; last done.
      exists (Returned (saved,x)),(view mid). split; first done.
      by exists ys,reason,(view u),answer,(view z),current.
    - apply check_attempt in Hcheck as (body & recover & -> & Hb & Hr).
      destruct Hrun as (ys & reason & mid & Hwork & Hnext).
      destruct (IHbody s _ _ _ Hlen Hb _ _ _ Hv Hwork) as [Hbody Hmid].
      destruct reason as [x|e].
      + destruct Hnext as [-> ->]. split; last done. by exists ys,(Returned x),(view mid).
      + have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hwork.
        destruct (IHhandler (push_frame (Some e) s) names recover ys
          (eq_trans He Hlen) Hr _ _ _ Hmid Hnext) as [Hhandler Ht].
        split; last done. by exists ys,(Raised e),(view mid).
    - apply check_finally in Hcheck as (body & cleanup & -> & Hb & Hc).
      rewrite evaluate_finally_with in Hrun. rewrite evaluate_finally_with.
      destruct Hrun as (ys & prior & mid & current & Hwork & Hlast & ->).
      destruct (IHbody s _ _ _ Hlen Hb _ _ _ Hv Hwork) as [Hbody Hmid].
      have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hwork.
      destruct (IHcleanup (exit_stack s prior) names cleanup ys
        (eq_trans He Hlen) Hc _ _ _ Hmid Hlast) as [Hcleanup Ht].
      split; last done. by exists ys,prior,(view mid),current.
    - destruct Hrun as (e & He & ->).
      unfold raise_error in He. destruct (visible_handler s) as [x|] eqn:Hvis.
      + destruct He as [-> ->]. split; last done.
        exists x. by rewrite /raise_error Hvis.
      + destruct (Hmissing _ _ _ Hv He) as [Hpub Ht]. split; last done.
        exists e. by rewrite /raise_error Hvis.
  Qed.
  End Service.

  Theorem project_statement s (names : list Name) source code xs :
    length xs = length names -> check_statement table names source = Some code ->
    projects (evaluate_statement high model table s names source xs)
      (evaluate_statement low actual table s names source xs).
  Proof.
    apply (project_statement_with inactive_unavailable inactive_unavailable); done.
  Qed.
End Projection.
