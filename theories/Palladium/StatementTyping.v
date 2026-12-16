From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ContextManager.
From SnakeEyes.Iris Require Import Contract ContextManager.
From SnakeEyes.Palladium Require Import Expression ExpressionMachine Phases PhaseWP SequentialWP
  StageJob ManagerControl WithTransfer WithWP StatementSlots WithTail WithTailWP
  Statements StatementCheck StatementRuns.

Section Conditions.
  Context `{EqDecision Name} {W Slot : Type} `{Countable Id}.
  Variable api : expression_runtime W Id.
  Variable model : context_model W Id Slot Id.
  Variable table : pools Id.
  Variable needs : list Id -> list instruction -> W -> Prop.
  Local Notation expr := (statement_expression api table).
  Local Notation sem := (evaluate_statement api model table).

  (* Name/shape checking covers all syntactic paths. Runtime services
     are needed only on reached paths. In particular, handles after
     suppression are justified at the actual post-cleanup world. *)
  Fixpoint statement_needs names (source : Stmt.statement Name) code xs w : Prop :=
    match source,code with
    | Stmt.End _, Stmt.Finish ops => needs xs ops w
    | Stmt.With operand name suite next, Stmt.Manage header _ body follow =>
        needs xs header w ∧
        ∀ saved v u,
          chain (expr names (Expr.Return operand) xs) (enter_context model)
            w (Returned (saved,v)) u ->
          statement_needs (name::names) suite body (v::xs) u ∧
          ∀ ys r mid t, sem (name::names) suite (v::xs) u (ys,r) mid ->
            leave_context model saved r mid (Returned Suppressed) t ->
            statement_needs (name::names) next follow ys t
    | _,_ => False
    end.
End Conditions.

Section Typing.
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
  Local Notation sem := (evaluate_statement api model table).
  Local Notation run := (statement_job jobs execute).

  Definition expression_rules :=
    (□ ∀ (names : list Name) s code xs w,
       ⌜length xs = length names⌝ -∗ ⌜object_code table names s = Some code⌝ -∗
       ⌜needs xs code w⌝ -∗ fixed ∗ refs xs -∗ runtime w None -∗
       job_wp δ (execute xs code)
         (acquire_post runtime hold (fixed ∗ refs xs) (expr names s xs) w))%I.

  Theorem typed_statement names (source : Stmt.statement Name) code xs w :
    length xs = length names -> check_statement table names source = Some code ->
    statement_needs api model table needs names source code xs w ->
    expression_rules -∗ pair_spec runtime hold (enter_context model) start -∗
    leave_spec model runtime hold empty leave -∗ close_locals hold runtime -∗
    statement_spec runtime hold fixed δ (sem names source) (run code) xs w.
  Proof.
    induction source as [result|operand name suite IHbody next IHnext] in names,code,xs,w |- *;
      intros Hlen Hcheck Hneeds; iIntros "#Hexpr #Hentry #Hleave #Hclose Hf Hxs Hw".
    - apply fmap_Some in Hcheck as (ops & Hcode & ->).
      change (needs xs ops w) in Hneeds.
      iApply wp_map_job.
      iPoseProof ("Hexpr" $! names result ops xs w with "[//] [//] [//] [$Hf $Hxs] Hw") as "H".
      iApply (sequential_wand with "H"). iIntros (out) "H".
      iDestruct "H" as (u Hr) "((Hf & Hxs) & Hout & Hw)". iExists u. iFrame. done.
    - apply check_manager_statement in Hcheck as
        (header & body & follow & -> & Hh & Hb & Hn).
      destruct Hneeds as [Hhead Henter].
      iApply (wp_scope_job model runtime hold fixed δ _ _ _ jobs _ _
        (expr names (Expr.Return operand) xs) (execute xs header) xs w
        with "Hentry [] Hleave Hclose [Hf Hxs Hw]").
      + iIntros (saved v u Ho). destruct (Henter _ _ _ Ho) as [Hbody Htail].
        iSplitL "".
        * iApply (IHbody (name::names) body (v::xs) u ltac:(by simpl; rewrite Hlen) Hb Hbody
            with "Hexpr Hentry Hleave Hclose").
        * iIntros (ys r mid t Hsuite Hl).
          have Hys : length ys = length (name::names).
          { have He : length ys = length (v::xs) :=
              statement_layout _ _ _ _ _ _ _ _ _ Hsuite.
            by rewrite He /= Hlen. }
          iApply (IHnext _ _ _ _ Hys Hn (Htail _ _ _ _ Hsuite Hl)
            with "Hexpr Hentry Hleave Hclose").
      + iApply ("Hexpr" $! names (Expr.Return operand) header xs w
          with "[//] [//] [//] [$Hf $Hxs] Hw").
  Qed.
End Typing.
