From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager ExceptionStack.
From SnakeEyes.Iris Require Import Contract ContextManager ContextScope.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine Phases PhaseWP SequentialWP
  StageJob ManagerControl WithTransfer WithWP StatementSlots WithTail WithTailWP
  Statements StatementCheck StatementRuns StatementRecovery StatementRecoveryWP
  StatementFinally StatementFinallyWP StatementRaise StatementRaiseWP.

Section Conditions.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : handler_stack Id -> expression_runtime W Id.
  Variable model : handler_stack Id -> context_model W Id Slot Id.
  Variable table : pools Id.
  Variable needs : handler_stack Id -> list Id -> list instruction -> W -> Prop.
  Local Notation expr t := (statement_expression (api t) table).
  Section Service.
  Variable missing : inactive_service W Id.
  Local Notation sem := (evaluate_statement_with api model table missing).

  (* Name/shape checking covers all syntactic paths. Runtime services
     are needed only on reached paths. In particular, handles after
     suppression are justified at the actual post-cleanup world. *)
  Fixpoint statement_needs_with s names (source : Stmt.statement Name) code xs w : Prop :=
    match source,code with
    | Stmt.Raise, Stmt.Propagate => raise_ready missing s w
    | Stmt.End _, Stmt.Finish ops => needs s xs ops w
    | Stmt.With operand name suite next, Stmt.Manage header _ body follow =>
        needs s xs header w ∧
        ∀ saved v u,
          chain (expr s names (Expr.Return operand) xs) (enter_context (model s))
            w (Returned (saved,v)) u ->
          statement_needs_with s (name::names) suite body (v::xs) u ∧
          ∀ ys r mid t, sem s (name::names) suite (v::xs) u (ys,r) mid ->
            leave_context (model s) saved r mid (Returned Suppressed) t ->
            statement_needs_with s (name::names) next follow ys t
    | Stmt.Attempt suite handler, Stmt.Handle body recover =>
        statement_needs_with s names suite body xs w ∧
        ∀ ys e u, sem s names suite xs w (ys,Raised e) u ->
          statement_needs_with (push_frame (Some e) s) names handler recover ys u
    | Stmt.Finally suite clause, Stmt.Ensure _ body cleanup =>
        statement_needs_with s names suite body xs w ∧
        ∀ ys prior mid, sem s names suite xs w (ys,prior) mid ->
          let t := exit_stack s prior in
          match clause with
          | Stmt.Run _ => match cleanup with
                          | Stmt.Finish ops => needs t ys ops mid
                          | _ => False
                          end
          | Stmt.Exit tail => statement_needs_with t names tail cleanup ys mid
          end
    | _,_ => False
    end.

  Lemma needs_finally_with s names suite clause mode body cleanup xs w :
    statement_needs_with s names (Stmt.Finally suite clause) (Stmt.Ensure mode body cleanup) xs w <->
    statement_needs_with s names suite body xs w ∧
    ∀ ys prior mid, sem s names suite xs w (ys,prior) mid ->
      statement_needs_with (exit_stack s prior) names (Stmt.tail clause) cleanup ys mid.
  Proof. by destruct clause. Qed.
  End Service.
  Local Notation sem := (evaluate_statement api model table).
  Definition statement_needs := statement_needs_with inactive_unavailable.

  Lemma needs_finally s names suite clause mode body cleanup xs w :
    statement_needs s names (Stmt.Finally suite clause) (Stmt.Ensure mode body cleanup) xs w <->
    statement_needs s names suite body xs w ∧
    ∀ ys prior mid, sem s names suite xs w (ys,prior) mid ->
      statement_needs (exit_stack s prior) names (Stmt.tail clause) cleanup ys mid.
  Proof. by destruct clause. Qed.
End Conditions.

Section Services.
  Context `{EqDecision Name} {State W Slot : Type} `{Countable Id,
    !invGS Σ, !ghost_varG Σ State}.
  Variable api : expression_runtime W Id.
  Variable model : context_model W Id Slot Id.
  Variable table : pools Id.
  Variable needs : list Id -> list instruction -> W -> Prop.
  Variable runtime : W -> option Id -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Variable fixed : iProp Σ.
  Variable δ : gname.
  Variable jobs : manager_jobs State Id Id Id.
  Variable execute : expression_job State Id.
  Local Notation drop := (job_binding δ (release_job jobs)).
  Local Notation lookup := (job_binding δ (lookup_job jobs)).
  Local Notation enter := (job_binding δ (enter_job jobs)).
  Local Notation start := (enter_binding (capture_binding drop lookup) enter drop).
  Local Notation exit := (job_binding δ (exit_job jobs)).
  Local Notation test := (job_binding δ (verdict_job jobs)).
  Local Notation restore := (job_binding δ (restore_job jobs)).
  Local Notation leave := (leave_binding drop exit test restore).
  Local Notation empty := (λ _ : Id, emp%I).
  Local Notation refs xs := ([∗ list] x ∈ xs, hold x)%I.
  Local Notation expr := (statement_expression api table).

  Definition expression_rules :=
    (□ ∀ (names : list Name) s code xs w,
       ⌜length xs = length names⌝ -∗ ⌜object_code table names s = Some code⌝ -∗
       ⌜needs xs code w⌝ -∗ fixed ∗ refs xs -∗ runtime w None -∗
       job_wp δ (execute xs code)
         (acquire_post runtime hold (fixed ∗ refs xs) (expr names s xs) w))%I.

  Definition statement_rules :=
    (expression_rules ∗ pair_spec runtime hold (enter_context model) start ∗
     leave_spec model runtime hold empty leave ∗ close_locals hold runtime)%I.
End Services.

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
  Local Notation expr t := (statement_expression (api t) table).
  Variable missing : inactive_service W Id.
  Local Notation sem := (evaluate_statement_with api model table missing).
  Local Notation run := (statement_job_with jobs execute missing).
  Local Notation rules t := (statement_rules (Name:=Name) (api t) (model t) table
    (needs t) (runtime t) hold fixed δ (jobs t) (execute t)).

  Theorem typed_statement s names (source : Stmt.statement Name) code xs w :
    length xs = length names -> check_statement table names source = Some code ->
    statement_needs_with api model table needs missing s names source code xs w ->
    (□ ∀ t, rules t) -∗ recovery_control runtime δ -∗ finally_control runtime hold δ -∗
    raise_control missing runtime hold fixed δ -∗
    statement_spec (runtime s) hold fixed δ (sem s names source) (run s code) xs w.
  Proof.
    revert s names code xs w. induction source as
      [result|operand name suite IHbody next IHnext|suite IHbody handler IHhandler|
       suite IHbody clause IHcleanup|] using Stmt.statement_cases; intros s names code xs w;
      intros Hlen Hcheck Hneeds; iIntros "#Hrules #Hcatch #Hfinal #Hraise Hf Hxs Hw".
    - apply fmap_Some in Hcheck as (ops & Hcode & ->).
      change (needs s xs ops w) in Hneeds.
      iPoseProof ("Hrules" $! s) as "[#Hexpr _]".
      iApply wp_map_job.
      iPoseProof ("Hexpr" $! names result ops xs w with "[//] [//] [//] [$Hf $Hxs] Hw") as "H".
      iApply (sequential_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (u Hr) "((Hf & Hxs) & Hout & Hw)". iExists u. iFrame. done.
    - apply check_manager_statement in Hcheck as
        (header & body & follow & -> & Hh & Hb & Hn).
      destruct Hneeds as [Hhead Henter].
      iPoseProof ("Hrules" $! s) as "(#Hexpr & #Hentry & #Hleave & #Hclose)".
      iApply (wp_scope_job (model s) (runtime s) hold fixed δ _ _ _ (jobs s) _ _
        (expr s names (Expr.Return operand) xs) (execute s xs header) xs w
        with "Hentry [] Hleave Hclose [Hf Hxs Hw]").
      + iIntros (saved v u Ho). destruct (Henter _ _ _ Ho) as [Hbody Htail].
        iSplitL "".
        * iApply (IHbody s (name::names) body (v::xs) u ltac:(by simpl; rewrite Hlen) Hb Hbody
            with "Hrules Hcatch Hfinal Hraise").
        * iIntros (ys r mid t Hsuite Hl).
          have Hys : length ys = length (name::names).
          { have He : length ys = length (v::xs) :=
              statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hsuite.
            by rewrite He /= Hlen. }
          iApply (IHnext s _ _ _ _ Hys Hn (Htail _ _ _ _ Hsuite Hl)
            with "Hrules Hcatch Hfinal Hraise").
      + iApply ("Hexpr" $! names (Expr.Return operand) header xs w
          with "[//] [//] [//] [$Hf $Hxs] Hw").
    - apply check_attempt in Hcheck as (body & recover & -> & Hb & Hr).
      destruct Hneeds as [Hbody Hhandler].
      iApply (wp_attempt runtime δ hold fixed _ _ _ _ s xs w with "Hcatch [] [] Hf Hxs Hw").
      + iApply (IHbody s names body xs w Hlen Hb Hbody with "Hrules Hcatch Hfinal Hraise").
      + iIntros (ys e u Hruns).
        have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hruns.
        iApply (IHhandler (push_frame (Some e) s) names recover ys u ltac:(by rewrite He Hlen) Hr (Hhandler _ _ _ Hruns)
          with "Hrules Hcatch Hfinal Hraise").
    - apply check_finally in Hcheck as (body & cleanup & -> & Hb & Hc).
      apply needs_finally_with in Hneeds as [Hbody Hcleanup].
      rewrite evaluate_finally_with.
      iApply (wp_finally runtime hold δ fixed _ _ _ _ _ s xs w with "Hfinal [] [] Hf Hxs Hw").
      + iApply (IHbody s names body xs w Hlen Hb Hbody with "Hrules Hcatch Hfinal Hraise").
      + iIntros (ys prior u Hrun).
        have He : length ys = length xs := statement_layout_with _ _ _ _ _ _ _ _ _ _ _ Hrun.
        iApply (IHcleanup (exit_stack s prior) names cleanup ys u (eq_trans He Hlen)
          Hc (Hcleanup _ _ _ Hrun) with "Hrules Hcatch Hfinal Hraise").
    - injection Hcheck as <-.
      iApply ("Hraise" $! s xs w with "[//] Hf Hxs Hw").
  Qed.
End Typing.
