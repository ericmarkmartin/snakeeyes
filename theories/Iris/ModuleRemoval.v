From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects StatusFilter ModuleRemoval
  PreserveError ImportExecution.
From SnakeEyes.Iris Require Import Contract Loan ScalarLoan ExceptionFilter StatusFilter RootedTest
  OnFailure PreserveError Realization.

Section Removal.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable p : profile W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable pop erase : binding Σ O (api_result unit E).
  Variable test : binding Σ E bool.
  Variable clear : binding Σ E unit.
  Local Notation choose := (λ w (_ : O),direct p w).
  Local Notation mapping := (StatusFilter.entry erase test clear).

  Definition entry := branch (inspect runtime choose) pop mapping.

  Theorem implement :
    loan_operation runtime hold scalar (ModuleRemoval.pop p) pop -∗
    loan_operation runtime hold scalar (ModuleRemoval.erase p) erase -∗
    exception_test_spec runtime (missing p) test -∗
    exception_clear_spec runtime (missing p) (ModuleRemoval.clear p) clear -∗
    loan_operation runtime hold scalar (ModuleRemoval.delete p) entry.
  Proof.
    iIntros "#Hdict #Hmap #Htest #Hclear !>" (key s) "Hkey Hw".
    iApply (run_branch runtime hold choose _ pop mapping key s _ with "[] Hkey Hw").
    - iApply inspect_ok.
    - iIntros "Hkey Hw". unfold ModuleRemoval.delete. destruct (direct p s).
      + by iApply ("Hdict" with "Hkey Hw").
      + iPoseProof (StatusFilter.implement runtime hold (missing p) (ModuleRemoval.clear p)
          (ModuleRemoval.erase p) erase test clear with "Hmap Htest Hclear") as "#Hbranch".
        by iApply ("Hbranch" $! key s with "Hkey Hw").
  Qed.

  Lemma realize :
    realizable pop -> realizable erase -> realizable test -> realizable clear ->
    realizable entry.
  Proof.
    intros. apply realize_branch; [apply realize_inspect|done|by apply StatusFilter.realize].
  Qed.
End Removal.

Section Public.
  Context {Σ : gFunctors} {W A O P E : Type}.
  Variable m : execution_model W A O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable saved : E -> iProp Σ.
  Variable take : binding Σ E unit.
  Variable erase : binding Σ O (api_result unit E).
  Variable merge : binding Σ (E * option E) E.
  Local Notation q := (ModuleRemoval.project m).

  Theorem assemble :
    save_spec runtime saved (λ _ s t,t = s) take -∗
    loan_operation runtime hold scalar (ModuleRemoval.delete q) erase -∗
    finish_spec runtime saved (restore (chain_error m)) merge -∗
    handler_spec runtime hold (ImportExecution.remove m) (handler take erase merge).
  Proof.
    iIntros "#Htake #Herase #Hmerge !>" (a old w) "Ha Hw".
    iPoseProof (implement_handler runtime saved hold (λ _ s t,t = s)
      (restore (chain_error m)) (ModuleRemoval.delete q) take erase merge
      with "Htake Herase Hmerge") as "#Hassembled".
    iApply (run_wand with "(Hassembled Ha Hw)"). iIntros (e) "H".
    iDestruct "H" as (t Hstep) "[Ha Hw]". iExists t. iFrame.
    iPureIntro. by apply remove_exact.
  Qed.
End Public.
