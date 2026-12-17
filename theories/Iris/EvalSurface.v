From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects FrameScopes Evaluation EvalStages
  EvalProgram EvalSurface.
From SnakeEyes.Iris Require Import Contract Ownership OperatorPhase GuardedUnary Loan
  Publication Evaluation PrivateReply EvalProgram EvalInputs EvalExport Realization.

Section Surface.
  Context {S A : Type} `{Countable Id}.
  Variable c : callbacks S A Id.
  Variable sc : scopes S A Id Id.
  Variable shape_of : S -> Id -> option shape.
  Variable dictionary mapping : S -> Id -> Prop.
  Local Notation model := (Runtime.EvalSurface.model c sc shape_of dictionary mapping).
  Local Notation step := (evaluate (EvalProgram.public c)).
  Local Notation admissible := (λ s env,valid model s env Evaluation.empty).

  Section Projection.
    Context {Σ : gFunctors} {Arg : Type}.
    Variable runtime : S -> option Id -> iProp Σ.
    Variable input : Arg -> environment Id -> iProp Σ.
    Variable api : binding Σ Arg (api_result Id Id).

    Theorem projection :
      eval_spec model runtime input api ⊣⊢ guarded_unary runtime input admissible step api.
    Proof.
      exact (GuardedUnary.equiv runtime input admissible (eval_code model) step api
        (λ s env _ out t,Runtime.EvalSurface.exact c sc shape_of dictionary mapping env s out t)).
    Qed.

    Lemma supply :
      unary_spec runtime input step api -∗ eval_spec model runtime input api.
    Proof. rewrite projection. apply guard. Qed.
  End Projection.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable pool : object_heap Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation state := (private_roots γ pool η).
  Local Notation runner := (EvalProgram.entry c pool γ η).

  Section Handles.
    Context {Handle L V : Type}.
    Variable receive : Handle -> Id -> iProp Σ.
    Variable optional : L -> option Id -> iProp Σ.
    Variable denotes : V -> option Handle -> Prop.
    Variable owns : Handle -> Id -> iProp Σ.
    Variable decode : binding Σ Handle Id.
    Variable resolve : binding Σ L (option Id).
    Variable give : binding Σ (api_result Id Id) V.
    Local Notation args := (EvalExport.input receive optional).
    Definition service := EvalExport.service runner denotes owns decode resolve give.

    Theorem implement :
      supported c pool ->
      loan_spec state receive hold decode -∗
      loan_spec state optional (accepted_ref hold) resolve -∗
      publication_spec state hold denotes owns give -∗
      eval_spec model state args service.
    Proof.
      iIntros (Hsafe) "Hread Hlocals Hgive". iApply (supply state args service).
      iApply (EvalExport.implement state hold step runner receive optional
        denotes owns decode resolve give with "Hread Hlocals Hgive []").
      iApply (EvalProgram.hidden c pool γ η (resources hold) Hsafe).
    Qed.

    Lemma realize :
      realizable decode -> realizable resolve -> realizable give -> realizable service.
    Proof.
      intros Hd Hr Hg. exact (EvalExport.realize runner denotes owns decode resolve give
        Hd Hr Hg (EvalProgram.realize c pool γ η)).
    Qed.
  End Handles.

  Definition logical := EvalExport.logical hold runner.
  Theorem logical_ok :
    supported c pool -> ⊢ eval_spec model state (logical_input hold) logical.
  Proof.
    intros Hsafe. iApply (supply state (logical_input hold) logical).
    iApply (EvalExport.logical_ok state hold step runner).
    iApply (EvalProgram.hidden c pool γ η (resources hold) Hsafe).
  Qed.

  Lemma realize_logical : realizable logical.
  Proof. exact (EvalExport.realize_logical hold runner (EvalProgram.realize c pool γ η)). Qed.
End Surface.
