From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Evaluation
  CompilerStages EvalStages ExpressionRun ExpressionStages.
From SnakeEyes.Iris Require Import Contract Argument Loan LoanProjection ResultLoan
  LengthConversion ScopedCall EvalInputs Realization RealizeEffects.
Require SnakeEyes.Iris.CompilerStages SnakeEyes.Iris.EvalStages.

Definition environment_for {O} (a : inputs * O * O) :=
  ExpressionRun.defaults (a.2,a.1.2).

Section Execution.
  Context {Σ : gFunctors} {W A O E T : Type}.
  Variable c : CompilerStages.profile W O E T.
  Variable e : EvalStages.profile W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : text -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation pair := (together bytes bytes).
  Local Notation args := (together pair hold).
  Local Notation actual := (resources hold).
  Local Notation p := (assemble c e).
  Local Notation action := (λ a : inputs * O,execute p a.1 a.2).

  Variable compile : binding Σ inputs (api_result O E).
  Variable evaluate : binding Σ (environment O) (api_result O E).
  Variable release : binding Σ O unit.
  Definition entry := ScopedCall.entry (reindex_binding compile fst)
    (reindex_binding evaluate environment_for) release.

  (* Retain globals across the compiler call. During evaluation hold
     both text loans outside the evaluator. No fictitious handle is
     supplied for the absent locals. *)
  Theorem implement :
    loan_operation runtime pair hold (CompilerStages.compile c) compile -∗
    loan_operation runtime actual hold (EvalStages.evaluate e) evaluate -∗
    drop_value_spec runtime hold (Runtime.EvalStages.drop e) release -∗
    loan_operation runtime args hold action entry.
  Proof.
    iIntros "#Hcompile #Heval #Hdrop".
    iApply (ScopedCall.implement runtime args hold hold (reindex_binding compile fst)
      (reindex_binding evaluate environment_for) release
      (λ a,CompilerStages.compile c a.1)
      (λ a co,EvalStages.evaluate e (Env co a.2 None)) (Runtime.EvalStages.drop e)
      with "[] [] Hdrop").
    - iApply (loan_project runtime args pair hold fst (CompilerStages.compile c) compile
        with "Hcompile").
      iIntros (a) "[$ Hg]". iIntros "$". by iFrame.
    - iApply (loan_project runtime (together args hold) actual hold environment_for
        (EvalStages.evaluate e) evaluate with "Heval").
      iIntros (a) "[[Htext Hg] Hco]". rewrite /environment_for default_resources.
      iSplitL "Hg Hco"; first by iFrame. iIntros "[Hco Hg]". by iFrame.
  Qed.

  Lemma realize :
    realizable compile -> realizable evaluate -> realizable release -> realizable entry.
  Proof.
    intros Hc He Hr. apply ScopedCall.realize; [by apply realize_reindex|by apply realize_reindex|done].
  Qed.
End Execution.

Section Services.
  Context {Σ : gFunctors} {W A O E T : Type}.
  Variable c : CompilerStages.profile W O E T.
  Variable e : EvalStages.profile W A O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : text -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable ticket : unit -> iProp Σ.
  Variable tree : T -> iProp Σ.
  Variable builtins : O -> iProp Σ.
  Variable activation : A -> iProp Σ.
  Variable first : Iris.CompilerStages.entries Σ O E T.
  Variable next : Iris.EvalStages.entries Σ A O E.

  Definition services := entry (Iris.CompilerStages.entry first)
      (Iris.EvalStages.entry next) (Iris.EvalStages.drop next).

  Theorem from_services :
    Iris.CompilerStages.primitives c runtime bytes hold ticket tree first -∗
    Iris.EvalStages.primitives e runtime (resources hold) hold builtins activation next -∗
    loan_operation runtime (together (together bytes bytes) hold) hold
      (λ a,execute (assemble c e) a.1 a.2) services.
  Proof.
    iIntros "#Hcompile #Heval".
    iApply (implement c e runtime bytes hold with "[] [] []").
    - by iApply (Iris.CompilerStages.implement with "Hcompile").
    - by iApply (Iris.EvalStages.implement with "Heval").
    - by iDestruct "Heval" as "(_ & _ & _ & _ & $)".
  Qed.

  Theorem realize_services :
    Iris.CompilerStages.realized first -> Iris.EvalStages.realized next -> realizable services.
  Proof.
    intros Hc He. apply realize.
    - exact (Iris.CompilerStages.realize first Hc).
    - exact (Iris.EvalStages.realize next He).
    - by destruct He as (_ & _ & _ & _ & He).
  Qed.
End Services.
