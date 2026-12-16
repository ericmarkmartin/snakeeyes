From Stdlib Require Import ssreflect.
From stdpp Require Import list countable.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression StatementSlots Statements StatementCheck
  StatementRaise StatementProjection CatchDecision CatchJobs CatchSlot CatchSource.

(* Transfer only completed runs. A handler expression may call the
   binding and change both parts of its state before the match. *)
Section Projection.
  Context `{EqDecision Name} {V W PublicSlot PrivateSlot : Type} `{Countable Id}.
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
  Local Notation guard api t g := (statement_expression (api t) table names (Expr.Return g)).

  Lemma project_catch_test e g ops xs :
    length xs = length names -> object_code table names (Expr.Return g) = Some ops ->
    projects_answer view valid
      (test_catch (public (active e)) e (guard high (active e) g) xs)
      (test_catch (private_policy (active e)) e (guard low (active e) g) xs).
  Proof.
    intros Hlen Hcode. apply project_chain.
    - exact (project_guard (active e) names _ _ xs Hlen Hcode).
    - exact (Hdecision (active e) e).
  Qed.

  Lemma project_arm e target suite body xs :
    length xs = length names ->
    check_statement table (arm_names target names) suite = Some body ->
    projects_answer view valid
      (arm_effect (arm_slot target) e
        (evaluate_statement_with high model table spec (active e) (arm_names target names) suite) xs)
      (arm_effect (arm_slot target) e
        (evaluate_statement_with low actual table impl (active e) (arm_names target names) suite) xs).
  Proof.
    intros Hlen Hb.
    pose proof (project_body (active e) _ _ _ _ (arm_length target names e xs Hlen) Hb) as Hbody.
    destruct target; last done. intros v r t Hv (inner & Hrun & ->).
    destruct (Hbody _ _ _ Hv Hrun) as [Hok Ht].
    split; last done. by exists inner.
  Qed.

  Lemma project_clauses e cases code xs :
    length xs = length names -> check_clauses table names cases = Some code ->
    projects_answer view valid
      (clauses_effect high model table spec public s names e cases xs)
      (clauses_effect low actual table impl private_policy s names e cases xs).
  Proof.
    intros Hlen. revert code. induction cases as [g target suite rest IH|suite|]; intros code Hcheck.
    - apply check_guard in Hcheck as (ops & body & tail & -> & _ & Hg & Hb & Htail).
      intros v out t Hv (a & u & Htest & Hrun).
      destruct (project_catch_test e _ _ _ Hlen Hg _ _ _ Hv Htest) as [Hok Hu].
      destruct a as [[|]|z].
      + destruct (project_arm e target _ _ xs Hlen Hb _ _ _ Hu Hrun) as [Hy Ht].
        split; last done. by exists (Returned true),(view u).
      + destruct (IH tail Htail _ _ _ Hu Hrun) as [Hn Ht].
        split; last done. by exists (Returned false),(view u).
      + destruct Hrun as [-> ->]. split; last done. by exists (Raised z),(view u).
    - apply fmap_Some in Hcheck as (body & Hb & ->).
      exact (project_body (active e) names _ _ xs Hlen Hb).
    - intros v out t Hv Hrun.
      apply (raise_same _ (active e) _ _ e _ _ eq_refl) in Hrun as [-> ->].
      split; last done. by apply (raise_same _ (active e) _ _ e _ _ eq_refl).
  Qed.

  Theorem project_try source code xs :
    check_try table names (length xs) source = Some code ->
    projects_answer view valid (try_effect high model table spec public s names source xs)
      (try_effect low actual table impl private_policy s names source xs).
  Proof.
    intros Hcheck v out t Hv (ys & r & u & Hbody & Hrun).
    apply check_try_valid in Hcheck as [Hp Hc]. apply parameters_valid in Hp as (_ & Hlen & Hb).
    destruct (project_body s names _ _ xs Hlen Hb _ _ _ Hv Hbody) as [Hok Hu].
    destruct r as [x|e].
    - destruct Hrun as [-> ->]. split; last done. by exists ys,(Returned x),(view u).
    - have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hbody.
      destruct (project_clauses e _ _ _ (eq_trans He Hlen) Hc _ _ _ Hu Hrun) as [Hresult Ht].
      split; last done. by exists ys,(Raised e),(view u).
  Qed.
End Projection.
