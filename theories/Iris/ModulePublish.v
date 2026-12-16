From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text CompilerStages ByteExecution ModulePublish.
From SnakeEyes.Iris Require Import Contract Argument Loan LoanProjection ResultLoan
  LengthConversion ScopedCall ByteExecution Realization RealizeEffects.

Section Publish.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : text -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation pair := (together bytes bytes).
  Local Notation inputs := (ByteExecution.input bytes hold).
  Local Notation result := (api_result O E).
  Variable compile : binding Σ CompilerStages.inputs result.
  Variable execute : binding Σ (request O) result.
  Variable drop : binding Σ O unit.

  Definition entry := ScopedCall.entry compile (reindex_binding execute argument) drop.

  (* Neither string is consumed by compilation. The name alone is
     lent again to the import step, alongside the temporary code. *)
  Theorem implement :
    loan_operation runtime pair hold (make p) compile -∗
    loan_operation runtime inputs hold (ByteExecution.execute (module_ops p)) execute -∗
    drop_value_spec runtime hold (release_code p) drop -∗
    loan_operation runtime pair hold (publish p) entry.
  Proof.
    iIntros "#Hcompile #Hexecute #Hdrop".
    iApply (ScopedCall.implement runtime pair hold hold compile (reindex_binding execute argument)
      drop (make p) (call p) (release_code p) with "Hcompile [] Hdrop").
    iApply (loan_project runtime (together pair hold) inputs hold argument
      (ByteExecution.execute (module_ops p)) execute with "Hexecute").
    iIntros (a) "[[Hs Hn] Hco]". iSplitL "Hn Hco"; first by iFrame.
    iIntros "[[[Hn Hco] _] _]". by iFrame.
  Qed.

  Lemma realize :
    realizable compile -> realizable execute -> realizable drop -> realizable entry.
  Proof.
    intros Hc He Hd. apply ScopedCall.realize; [done|by apply realize_reindex|done].
  Qed.
End Publish.
