From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Contract ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine SequentialWP Phases
  PhaseWP ManagerControl StatementSlots WithTailRuns WithTailWP StatementRecoveryWP
  StatementFinallyWP StatementRaise StatementRaiseWP Statements StatementCheck StatementRuns
  StatementTyping StatementAssign StatementAssignWP CatchDecision CatchJobs CatchSlot CatchSlotWP CatchWP
  NestedCatch NestedCatchRuns.

Section Conditions.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Variable needs : handler_stack Id -> list Id -> list instruction -> W -> Prop.
  Variable missing : inactive_service W Id.
  Variable policy : handler_stack Id -> catch_policy W Id.
  Local Notation sem := (suite_effect api model table missing policy).
  Local Notation expr s names e := (statement_expression (api s) table names (Expr.Return e)).

  (* Every nested arm must lower, but only reached code needs a
     service proof. In particular, a nested failing call changes
     both the locals and the world used to check its outer handler. *)
  Fixpoint suite_needs s names (source : Suite.source Name) (code : Suite.code) xs w : Prop :=
    match source,code with
    | Suite.Leaf stmt, Suite.Leaf ops =>
        statement_needs_with api model table needs missing s names stmt ops xs w
    | Suite.Try body cases, Suite.Try first arms =>
        suite_needs s names body first xs w ∧
        ∀ ys e u, sem s names body xs w (ys,Raised e) u ->
          handler_needs (push_frame (Some e) s) names e cases arms ys u
    | Suite.With op name body next, Suite.With ops _ inside follow =>
        needs s xs ops w ∧
        ∀ saved v u,
          chain (expr s names op xs) (enter_context (model s)) w (Returned (saved,v)) u ->
          suite_needs s (name::names) body inside (v::xs) u ∧
          ∀ ys r mid t, sem s (name::names) body (v::xs) u (ys,r) mid ->
            leave_context (model s) saved r mid (Returned Suppressed) t ->
            suite_needs s (name::names) next follow ys t
    | Suite.Finally _ body cleanup, Suite.Finally _ first tail =>
        suite_needs s names body first xs w ∧
        ∀ ys prior u, sem s names body xs w (ys,prior) u ->
          suite_needs (exit_stack s prior) names cleanup tail ys u
    | Suite.Evaluate rhs dest next, Suite.Evaluate ops site tail =>
        needs s xs ops w ∧
        ∀ v u, expr s names rhs xs w (Returned v) u ->
          suite_needs s (LocalStore.after_names dest names) next tail
            (LocalStore.values site v xs) u
    | _,_ => False
    end
  with handler_needs t names e (cases : Suite.handlers Name) (arms : Suite.arms) xs w : Prop :=
    match cases,arms with
    | Suite.Guard guard target body rest, Suite.Guard ops slot inside tail =>
        let evaluate := expr t names guard in
        let test := test_catch (policy t) e evaluate xs in
        needs t xs ops w ∧
        (∀ x u, evaluate xs w (Returned x) u -> match_ready (policy t) e x u) ∧
        (∀ u, test w (Returned true) u ->
          suite_needs t (arm_names target names) body inside (arm_inputs slot e xs) u) ∧
        (∀ u, test w (Returned false) u -> handler_needs t names e rest tail xs u)
    | Suite.Always body, Suite.Always first => suite_needs t names body first xs w
    | Suite.Escape, Suite.Escape => True
    | _,_ => False
    end.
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
  Local Notation active s e := (push_frame (Some e) s).
  Local Notation rules t := (statement_rules (Name:=Name) (api t) (model t) table
    (needs t) (runtime t) hold fixed δ (jobs t) (execute t)).
  Local Notation sem := (suite_effect api model table missing policy).
  Local Notation arms := (handler_effect api model table missing policy).
  Local Notation run := (suite_job jobs execute missing policy).
  Local Notation choose := (handler_job jobs execute missing policy).
  Local Notation layout := (suite_layout api model table missing policy).
  Local Notation ready := (suite_needs api model table needs missing policy).
  Local Notation paths := (handler_needs api model table needs missing policy).
  Local Notation spec t := (statement_spec (runtime t) hold fixed δ).

  Definition suite_rules :=
    ((□ ∀ t, rules t) ∗ recovery_control runtime δ ∗ finally_control runtime hold δ ∗
     raise_control missing runtime hold fixed δ ∗
     (□ ∀ s e, handled_access (runtime (active s e)) hold e) ∗
     (□ ∀ s e, decision_control (policy (active s e)) e (runtime (active s e)) hold δ))%I.

  Theorem nested_typing :
    (∀ (source : Suite.source Name) s names code xs w,
      length xs = length names -> check_suite table names source = Some code ->
      ready s names source code xs w -> suite_rules -∗
      spec s (sem s names source) (run s code) xs w) ∧
    (∀ (cases : Suite.handlers Name) s names code xs e w,
      length xs = length names -> check_handlers table names cases = Some code ->
      paths (active s e) names e cases code xs w -> suite_rules -∗
      spec (active s e) (arms (active s e) names e cases) (choose (active s e) e code) xs w).
  Proof.
    apply Suite.induction.
    - intros stmt s names code xs w Hlen Hcheck Hneeds.
      apply fmap_Some in Hcheck as (ops & Hops & ->).
      iIntros "(#Hrules & #Hcatch & #Hfinal & #Hraise & _)".
      iApply (typed_statement api model table needs runtime hold fixed δ jobs execute missing
        s names stmt ops xs w Hlen Hops Hneeds with "Hrules Hcatch Hfinal Hraise").
    - intros body Hb cases Hc s names code xs w Hlen Hcheck Hneeds.
      apply checked_try in Hcheck as (first & tail & -> & Hfirst & Htail).
      destruct Hneeds as [Hbody Hhandler].
      iIntros "#H". iPoseProof "H" as "(_ & #Hcatch & _)".
      iApply (wp_attempt runtime δ hold fixed _ _ _ _ s xs w with "Hcatch [] []").
      + iApply (Hb _ _ _ _ _ Hlen Hfirst Hbody with "H").
      + iIntros (ys e u Hfailed).
        have He : length ys = length xs := layout s names body _ _ _ _ Hfailed.
        iApply (Hc s names tail ys e u (eq_trans He Hlen) Htail (Hhandler _ _ _ Hfailed) with "H").
    - intros op name body Hb next Hn s names code xs w Hlen Hcheck Hneeds.
      apply checked_with in Hcheck as (ops & inside & follow & -> & Hops & Hi & Hfollow).
      destruct Hneeds as [Hhead Henter].
      iIntros "#H Hf Hxs Hw". iPoseProof "H" as "[#Hrules _]".
      iPoseProof ("Hrules" $! s) as "(#Hexpr & #Hentry & #Hleave & #Hclose)".
      iApply (wp_scope_job (model s) (runtime s) hold fixed δ _ _ _ (jobs s) _ _
        (statement_expression (api s) table names (Expr.Return op) xs) (execute s xs ops) xs w
        with "Hentry [] Hleave Hclose [Hf Hxs Hw]").
      + iIntros (saved v u Ho). destruct (Henter _ _ _ Ho) as [Hbody Htail].
        iSplitL "".
        * iApply (Hb s (name::names) inside (v::xs) u ltac:(by simpl; rewrite Hlen)
            Hi Hbody with "H").
        * iIntros (ys r mid t Hsuite Hl).
          have He : length ys = length (v::xs) := layout s (name::names) body _ _ _ _ Hsuite.
          iApply (Hn s (name::names) follow ys t ltac:(by rewrite He /= Hlen)
            Hfollow (Htail _ _ _ _ Hsuite Hl) with "H").
      + iApply ("Hexpr" $! names (Expr.Return op) ops xs w
          with "[//] [//] [//] [$Hf $Hxs] Hw").
    - intros mode body Hb cleanup Hc s names code xs w Hlen Hcheck Hneeds.
      apply checked_finally in Hcheck as (first & tail & -> & Hfirst & Htail).
      destruct Hneeds as [Hbody Hcleanup].
      iIntros "#H". iPoseProof "H" as "(_ & _ & #Hfinal & _)".
      iApply (wp_finally runtime hold δ fixed _ _ _ _ _ s xs w with "Hfinal [] []").
      + iApply (Hb _ _ _ _ _ Hlen Hfirst Hbody with "H").
      + iIntros (ys prior u Hrun).
        have He : length ys = length xs := layout s names body _ _ _ _ Hrun.
        iApply (Hc (exit_stack s prior) names tail ys u (eq_trans He Hlen)
          Htail (Hcleanup _ _ _ Hrun) with "H").
    - intros rhs dest next Hn s names code xs w Hlen Hcheck Hneeds.
      apply checked_eval in Hcheck as (ops & tail & -> & Hrhs & Htail).
      destruct Hneeds as [Hhead Hmore].
      iIntros "#H Hf Hxs Hw". iPoseProof "H" as "[#Hrules _]".
      iPoseProof ("Hrules" $! s) as "(#Hexpr & _ & _ & #Hclose)".
      iApply (wp_assign _ _ _ _ _ _ _ _ _ xs w with "Hclose [Hf Hxs Hw] []").
      + iApply ("Hexpr" $! names (Expr.Return rhs) ops xs w
          with "[//] [//] [//] [$Hf $Hxs] Hw").
      + iIntros (v u Hrun).
        iApply (Hn _ _ tail _ u (LocalStore.length_after dest names v xs Hlen)
          Htail (Hmore _ _ Hrun) with "H").
    - intros guard target body Hb rest Hr s names code xs e w Hlen Hcheck Hneeds.
      apply checked_guard in Hcheck as (ops & inside & tail & -> & _ & Hg & Hi & Htail).
      destruct Hneeds as (Hguard & Hready & Hyes & Hno).
      iIntros "#H Hf Hxs Hw". iPoseProof "H" as "(#Hrules & _ & _ & _ & #Haccess & #Hmatch)".
      iPoseProof ("Hrules" $! (active s e)) as "(#Hexpr & _ & _ & #Hclose)".
      iApply (wp_select_catch _ _ _ _ _ _ _ _ _ _ xs w Hready with "[] [Hf Hxs Hw] []").
      + iApply "Hmatch".
      + iApply ("Hexpr" $! names (Expr.Return guard) ops xs w with "[//] [//] [//] [$Hf $Hxs] Hw").
      + iIntros ([|] u Htest).
        * iApply (wp_arm _ _ _ _ _ _ (arm_slot target) e xs u with "[] Hclose").
          { iApply "Haccess". }
          iApply (Hb _ _ inside _ u (arm_length target _ _ _ Hlen) Hi (Hyes u Htest) with "H").
        * iApply (Hr s _ tail xs e u Hlen Htail (Hno u Htest) with "H").
    - intros body Hb s names code xs e w Hlen Hcheck Hneeds.
      apply fmap_Some in Hcheck as (first & Hfirst & ->). by apply Hb.
    - intros s names code xs e w _ [= <-] _.
      iIntros "(_ & _ & _ & #Hraise & _)".
      iApply ("Hraise" $! (active s e) xs w with "[]"). iPureIntro. by apply (raise_active _ _ _ e).
  Qed.

  Theorem typed_suite s names (source : Suite.source Name) code xs w :
    lower_suite table names (length xs) source = Some code -> ready s names source code xs w ->
    suite_rules -∗ spec s (sem s names source) (run s code) xs w.
  Proof.
    intros Hlower Hneeds. apply lower_suite_valid in Hlower as (_ & Hlen & Hcheck).
    by apply (proj1 nested_typing).
  Qed.
End Typing.
