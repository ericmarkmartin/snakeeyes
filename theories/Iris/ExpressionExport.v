From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text Evaluation Compilation CompilerStages
  CompilerProgram EvalProgram ExpressionRun ExpressionStages ExpressionProgram.
From SnakeEyes.Iris Require Import Contract Loan Publication PairExport ScalarLoan Ownership
  PrivateReply GuardedUnary Realization RealizePublication ExpressionClient ExpressionProgram.

Section Export.
  Context {S A T : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : CompilerProgram.callbacks S Id T.
  Variable e : EvalProgram.callbacks S A Id.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation current := (private_roots γ pool η).
  Local Notation hold := (root γ).
  Local Notation runner := (ExpressionProgram.entry c e pool γ η).
  Local Notation model := (ExpressionProgram.public c e).
  Local Notation safe := (ExpressionProgram.supported c e pool).

  Section Handles.
    Context {Str Hand K V : Type}.
    Variable bytes : Str -> text -> iProp Σ.
    Variable payload : text -> iProp Σ.
    Variable receiver : Hand -> Id -> iProp Σ.
    Variable denotes : V -> option K -> Prop.
    Variable owns : K -> Id -> iProp Σ.
    Variable read : binding Σ Str text.
    Variable resolve : binding Σ Hand Id.
    Variable give : binding Σ (api_result Id Id) V.
    Definition service := PairExport.service runner denotes owns (pair_binding read read) resolve give.

    Theorem implement valid :
      safe ->
      loan_spec current bytes payload read -∗
      loan_spec current receiver hold resolve -∗
      publication_spec current hold denotes owns give -∗
      ExpressionClient.spec model valid current bytes receiver service.
    Proof.
      iIntros (Hsafe) "#Hread Hresolve Hpub".
      iApply (guard current _ _ (action model) service).
      iApply (PairExport.implement current hold (action model) runner
        (pair_resources bytes bytes) receiver (pair_loan payload payload) hold
        denotes owns (pair_binding read read) resolve give with "[] Hresolve Hpub []").
      - by iApply (loan_pair with "Hread Hread").
      - iApply (ExpressionProgram.hidden c e pool γ η payload Hsafe).
    Qed.

    Theorem exported (m : compiler S A Id Id T) :
      ExpressionRun.compatible model (ExpressionRun.project m) -> safe ->
      loan_spec current bytes payload read -∗
      loan_spec current receiver hold resolve -∗
      publication_spec current hold denotes owns give -∗
      ExpressionClient.spec (ExpressionRun.project m) (valid_defaults (evaluator_model m))
        current bytes receiver service.
    Proof.
      iIntros (Hfit Hsafe) "Hread Hresolve Hpub".
      iApply (ExpressionClient.refine _ _ _ _ _ _ _ Hfit).
      by iApply (implement _ Hsafe with "Hread Hresolve Hpub").
    Qed.

    Lemma realize :
      realizable read -> realizable resolve -> realizable give -> realizable service.
    Proof.
      intros Hr Hresolve Hg. apply PairExport.realize; [by apply realize_pair|done|done|].
      apply ExpressionProgram.realize.
    Qed.
  End Handles.

  Definition logical := service (@eq (option Id)) (logical_handle hold)
    identity_binding identity_binding publish_logical.

  Theorem logical_ok valid :
    safe -> ⊢ ExpressionClient.spec model valid current
      (logical_handle scalar) (logical_handle hold) logical.
  Proof.
    intros Hsafe.
    iApply (implement _ scalar _ _ _ _ _ _ valid Hsafe with "[] [] []");
      first [iApply logical_loan|iApply logical_publication].
  Qed.

  Theorem realize_logical : realizable logical.
  Proof. apply realize; [apply realize_identity|apply realize_identity|apply RealizePublication.realize_logical]. Qed.
End Export.
