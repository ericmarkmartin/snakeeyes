From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram CacheLedger Ledger
  RequiredLedger ExtendedStages ExtendedLedger ExtendedProgram CheckedProgram RetryCapture.
From SnakeEyes.Iris Require Import Ownership Argument ArgumentList RootList
  Loan LoanProjection Realization RealizeEffects RegisteredReply RegisteredRetry
  RegisteredRequired ExtendedInputs ExtendedCoverage ExtendedProgram CheckedProgram.

Section Calls.
  Context {S A : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable c : callbacks S A Id.
  Variable pool : object_heap Id.
  Variable diagnose : S -> Id * S.
  Variable loans : list Id.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation public := (Runtime.CheckedProgram.public c diagnose).
  Local Notation counted := (Runtime.CheckedProgram.counted c diagnose).
  Local Notation invoke := (Runtime.CheckedProgram.run c diagnose).
  Local Notation entry := (Iris.CheckedProgram.entry c pool diagnose γ η).
  Local Notation current := (registered γ pool η).
  Local Notation held := (list_roots γ loans).
  Local Notation use x := (reindex_binding entry (λ _ : unit,x)).
  Local Notation borrowed := (λ _ : unit,held).
  Local Notation action x := (λ _ : unit,counted x).

  Lemma account x : tracks ∅ (issued_roots Some) (public x) (counted x).
  Proof.
    apply RequiredLedger.account. exact (track_evaluate _ _ (ExtendedProgram.linked c) x).
  Qed.

  (* A single protected list can cover two different argument vectors.
     No second occurrence is required for an input used in both calls. *)
  Lemma lend x :
    supported c pool -> ready pool diagnose -> covers loans (slots x) ->
    ⊢ loan_operation current borrowed (root γ) (action x) (use x).
  Proof.
    intros Hsafe Herr Hcover.
    iApply (loan_project current borrowed (ExtendedInputs.resources (member loans)) (root γ)
      (λ _ : unit,x) counted entry).
    - intros []. rewrite coverage. iIntros "H". iSplit; first done. by iIntros "_".
    - iApply (Iris.CheckedProgram.implement c pool diagnose γ η _ Hsafe Herr).
  Qed.

  Theorem execute x y s rs old r t :
    supported c pool -> ready pool diagnose ->
    covers loans (slots x) -> covers loans (slots y) ->
    RetryCapture.run (invoke x) (λ _,invoke y) s = (old,r,t) ->
    held -∗ current (s,rs) None ==∗ held ∗ returned γ pool η rs old r t.
  Proof.
    iIntros (Hsafe Herr Hfirst Hnext Hrun) "Hheld Hw".
    iApply (RegisteredRetry.program γ pool η borrowed (action x) (λ _,action y)
      (use x) (λ _,use y) tt (public x) (λ _,public y)
      (invoke x) (λ _,invoke y) s rs old r t (account x) (λ _,account y)
      (CheckedProgram.run_ok c diagnose x) (λ _,CheckedProgram.run_ok c diagnose y)
      Hrun with "[] [] Hheld Hw").
    - apply realize_reindex,Iris.CheckedProgram.realize.
    - intros e. apply realize_reindex,Iris.CheckedProgram.realize.
    - by iApply lend.
    - iIntros (e). by iApply lend.
  Qed.
End Calls.
