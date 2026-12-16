From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine SequentialWP Phases
  PhaseWP ManagerControl StatementSlots WithTailRuns WithTailWP StatementRecoveryWP
  StatementFinallyWP StatementRaise StatementRaiseWP Statements StatementCheck StatementRuns
  StatementTyping CatchDecision CatchJobs CatchSlot CatchSource CatchRuns CatchSlotWP CatchWP.

Section Conditions.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Variable needs : handler_stack Id -> list Id -> list instruction -> W -> Prop.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable names : list Name.
  Local Notation active e := (push_frame (Some e) s).
  Local Notation ready t := (statement_needs_with api model table needs missing t names).

  (* Lowering checks the shape of every arm. Object-specific facts
     are required only along reachable paths, including any effects
     of a nonmatching target expression on the following guard. *)
  Fixpoint clauses_need e cs code xs w : Prop :=
    match cs,code with
    | Catch.Guard guard name suite rest, Catch.Checked ops slot body tail =>
        let t := active e in
        let target := statement_expression (api t) table names (Expr.Return guard) in
        let test := test_catch (policy t) e target xs in
        needs t xs ops w ∧
        (∀ x u, target xs w (Returned x) u -> match_ready (policy t) e x u) ∧
        (∀ u, test w (Returned true) u ->
          statement_needs_with api model table needs missing t (arm_names name names)
            suite body (arm_inputs slot e xs) u) ∧
        (∀ u, test w (Returned false) u -> clauses_need e rest tail xs u)
    | Catch.Otherwise suite, Catch.Always body => ready (active e) suite body xs w
    | Catch.Unhandled, Catch.Escape => True
    | _,_ => False
    end.

  Definition try_needs source code xs w :=
    let protected := Catch.protected source in
    ready s protected (Catch.suite code) xs w ∧
    ∀ ys e u, evaluate_statement_with api model table missing s names protected
      xs w (ys,Raised e) u ->
        clauses_need e (Catch.handlers source) (Catch.tests code) ys u.
End Conditions.

Section Typing.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id,
    !invGS Σ, !ghost_varG Σ (W * option Id)}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Variable needs : handler_stack Id -> list Id -> list instruction -> W -> Prop.
  Variable runtime : handler_stack Id -> W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable fixed : iProp Σ.
  Variable δ : gname.
  Variable jobs : handler_stack Id -> manager_jobs (W * option Id) Id Id Id.
  Variable execute : handler_stack Id -> expression_job (W * option Id) Id.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Variable s : handler_stack Id.
  Variable names : list Name.
  Local Notation active e := (push_frame (Some e) s).
  Local Notation rules t := (statement_rules (Name:=Name) (api t) (model t) table
    (needs t) (runtime t) hold fixed δ (jobs t) (execute t)).
  Local Notation access e := (handled_access (runtime (active e)) hold e).
  Local Notation matches e := (decision_control (policy (active e)) e (runtime (active e)) hold δ).
  Local Notation stmt := (typed_statement api model table needs runtime hold fixed δ
    jobs execute missing).

  Lemma typed_clauses e cs code xs w :
    length xs = length names -> check_clauses table names cs = Some code ->
    clauses_need api model table needs missing policy s names e cs code xs w ->
    (□ ∀ t, rules t) -∗ recovery_control runtime δ -∗ finally_control runtime hold δ -∗
    raise_control missing runtime hold fixed δ -∗ access e -∗ matches e -∗
    statement_spec (runtime (active e)) hold fixed δ
      (clauses_effect api model table missing policy s names e cs)
      (clauses_job jobs execute missing policy s e code) xs w.
  Proof.
    intros Hlen. revert code w. induction cs as [guard target suite rest IH|suite|];
      intros code w Hcheck Hneeded; iIntros "#Hrules #Hcatch #Hfinal #Hraise #Haccess #Hmatch".
    - apply check_guard in Hcheck as (ops & body & tail & -> & _ & Hg & Hb & Htail).
      destruct Hneeded as (Hguard & Hready & Hyes & Hno).
      iIntros "Hf Hxs Hw". iPoseProof ("Hrules" $! (active e)) as "(#Hexpr & _ & _ & #Hclose)".
      iApply (wp_select_catch _ _ _ _ _ _ _ _ _ _ xs w Hready with "Hmatch [Hf Hxs Hw] []").
      + iApply ("Hexpr" $! names (Expr.Return guard) ops xs w
          with "[//] [//] [//] [$Hf $Hxs] Hw").
      + iIntros ([|] u Htest).
        * iApply (wp_arm _ _ _ _ _ _ (arm_slot target) e xs u with "Haccess Hclose").
          iApply (stmt (active e) _ suite body _ u (arm_length target _ _ _ Hlen) Hb (Hyes u Htest)
            with "Hrules Hcatch Hfinal Hraise").
        * iApply (IH tail u Htail (Hno u Htest) with "Hrules Hcatch Hfinal Hraise Haccess Hmatch").
    - apply fmap_Some in Hcheck as (body & Hb & ->).
      iApply (stmt (active e) names suite body xs w Hlen Hb Hneeded
        with "Hrules Hcatch Hfinal Hraise").
    - injection Hcheck as <-. iApply ("Hraise" $! (active e) xs w with "[]").
      iPureIntro. by apply (raise_active _ _ _ e).
  Qed.

  Theorem typed_try source code xs w :
    check_try table names (length xs) source = Some code ->
    try_needs api model table needs missing policy s names source code xs w ->
    (□ ∀ t, rules t) -∗ recovery_control runtime δ -∗ finally_control runtime hold δ -∗
    raise_control missing runtime hold fixed δ -∗ (□ ∀ e, access e) -∗ (□ ∀ e, matches e) -∗
    statement_spec (runtime s) hold fixed δ
      (try_effect api model table missing policy s names source)
      (try_job jobs execute missing policy s code) xs w.
  Proof.
    intros Hcheck [Hfirst Hrest]. apply check_try_valid in Hcheck as [Hp Htests].
    apply parameters_valid in Hp as (_ & Hlen & Hb).
    iIntros "#Hrules #Hcatch #Hfinal #Hraise #Haccess #Hmatch".
    iApply (wp_attempt runtime δ hold fixed _ _ _ _ s xs w with "Hcatch [] []").
    - iApply (stmt s names _ _ xs w Hlen Hb Hfirst with "Hrules Hcatch Hfinal Hraise").
    - iIntros (ys e u Hr).
      have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hr.
      iApply (typed_clauses e _ _ ys u (eq_trans He Hlen) Htests (Hrest _ _ _ Hr)
        with "Hrules Hcatch Hfinal Hraise [] []"); [iApply "Haccess"|iApply "Hmatch"].
  Qed.
End Typing.
