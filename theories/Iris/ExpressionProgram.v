From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Text CacheProgram CompilerStages
  CompilerProgram EvalProgram ExpressionRun ExpressionProgram.
From SnakeEyes.Iris Require Import Contract Ownership Loan ResultLoan RegisteredReply
  RegisteredDrop RegisteredResult RegisteredCall CountedTransition PrivateReply
  Realization EvalInputs CompilerProgram EvalProgram ExpressionStages.

Section Execution.
  Context {S A T : Type} `{Countable Id}.
  Variable c : CompilerProgram.callbacks S Id T.
  Variable e : EvalProgram.callbacks S A Id.
  Variable pool : object_heap Id.
  Local Notation request := (inputs * Id)%type.
  Local Notation action model := (λ a : request,ExpressionRun.execute model a.1 a.2).
  Local Notation plain := (action (Runtime.ExpressionProgram.public c e)).
  Local Notation observed := (action (Runtime.ExpressionProgram.counted c e)).

  Definition supported := CompilerProgram.supported c pool ∧ EvalProgram.supported e pool.

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation current := (registered γ pool η).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation result := (returned γ pool η).
  Local Notation compile := (CompilerProgram.entry c pool γ η).
  Local Notation evaluate := (EvalProgram.entry e pool γ η).
  Local Notation drop := (RegisteredDrop.entry γ pool η Some (EvalProgram.release e)).

  Definition entry := ExpressionStages.entry compile evaluate drop.

  Theorem realize : realizable entry.
  Proof.
    exact (ExpressionStages.realize compile evaluate drop (CompilerProgram.realize c pool γ η)
      (EvalProgram.realize e pool γ η)
      (RegisteredDrop.realize γ pool η Some (EvalProgram.release e))).
  Qed.

  Variable bytes : text -> iProp Σ.
  Local Notation args := (together (together bytes bytes) hold).

  Theorem implement : supported -> ⊢ loan_operation current args hold observed entry.
  Proof.
    intros [Hc He].
    iApply (ExpressionStages.implement (Runtime.CompilerProgram.counted c)
      (Runtime.EvalProgram.counted e) current bytes hold compile evaluate drop).
    - iApply (CompilerProgram.implement c pool γ η bytes Hc).
    - iApply (EvalProgram.implement e pool γ η (resources hold) He).
    - iApply (RegisteredDrop.implement γ pool η Some (EvalProgram.release e)).
  Qed.

  Local Notation account := (λ a : request,ExpressionProgram.linked c e a.1 a.2).

  Lemma hidden : supported ->
    ⊢ loan_operation (private_roots γ pool η) args hold plain entry.
  Proof.
    intros Hsafe. iApply (RegisteredCall.hide γ pool η args plain observed entry account).
    iApply (implement Hsafe).
  Qed.

  Theorem execute a g s rs out t :
    supported -> ExpressionProgram.run c e a g s = (out,t) ->
    args (a,g) -∗ store s rs None ==∗ args (a,g) ∗ result rs out t.
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iApply (RegisteredCall.execute γ pool η args plain observed entry account (a,g)
      (ExpressionProgram.run c e a g) s rs out t realize
      (ExpressionProgram.run_ok c e a g) Hrun with "[] Ha Hw").
    iApply (implement Hsafe).
  Qed.
End Execution.
