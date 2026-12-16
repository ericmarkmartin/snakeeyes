From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects CacheProgram CacheLedger
  EvaluationLedger ModuleEvaluation ModuleRunner.
From SnakeEyes.Iris Require Import Contract Ownership Loan ResultLoan CountedTransition
  RegisteredReply RegisteredResult RegisteredError RegisteredStorage RegisteredTable
  RegisteredRemoval RegisteredCall PrivateReply ModuleEvaluation Realization.

Section Execution.
  Context {S : Type} `{Countable Id}.
  Variable c : callbacks S Id.
  Variable pool : object_heap Id.
  Local Notation p := (table c).
  Local Notation cleanup := (ModuleRunner.cleanup c).
  Local Notation m := (public c).
  Local Notation q := (ModuleRunner.counted c).

  Definition supported :=
    RegisteredTable.supported p pool ∧ RegisteredRemoval.supported p cleanup pool ∧
    RegisteredReply.ready pool Some (eval c) ∧ RegisteredError.ready pool (absent c).

  Context `{!objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Local Notation hold := (root γ).
  Local Notation pair := (together hold hold).
  Local Notation args := (together hold pair).
  Local Notation current := (registered γ pool η).
  Local Notation store := (CountedTransition.counted γ pool η).
  Local Notation state := (private_roots γ pool η).
  Local Notation plain := (ModuleEvaluation.execute m).
  Local Notation observed := (ModuleEvaluation.execute q).
  Local Notation account := (λ a,track_execute m q a (linked c)).
  Local Notation result := (returned γ pool η).

  Definition services := Entries (answer γ pool η Some (eval c))
    (RegisteredRemoval.handler p cleanup pool γ η)
    (RegisteredTable.entry p pool γ η)
    (report γ pool η (absent c) Raised) (RegisteredStorage.drop p γ pool η).
  Definition entry := ModuleEvaluation.entry services.

  Theorem implement :
    supported -> ⊢ loan_operation current args hold observed entry.
  Proof.
    intros (Ht & Hr & He & Hm).
    iApply (ModuleEvaluation.implement q current hold services).
    iSplit; first iApply (implement_reply γ pool η Some (eval c) pair He).
    iSplit; first iApply (RegisteredRemoval.implement p cleanup pool γ η Hr).
    iSplit; first iApply (RegisteredTable.implement p pool γ η Ht).
    iSplit; [iApply (reject_ok γ pool η hold hold _ Hm)|iApply (drop_ok p γ pool η)].
  Qed.

  Lemma realize : realizable entry.
  Proof.
    apply ModuleEvaluation.realize. repeat apply conj.
    - apply realize_answer.
    - apply RegisteredRemoval.realize.
    - apply RegisteredTable.realize.
    - apply realize_report.
    - apply realize_counted.
  Qed.

  Lemma hidden : supported -> ⊢ loan_operation state args hold plain entry.
  Proof.
    intros Hsafe. iApply (hide γ pool η args plain observed entry account).
    iApply (implement Hsafe).
  Qed.

  Theorem execute a s rs out t :
    supported -> ModuleRunner.run c a s = (out,t) ->
    args a -∗ store s rs None ==∗ args a ∗ result rs out t.
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iApply (RegisteredCall.execute γ pool η args plain observed entry account
      a (ModuleRunner.run c a) s rs out t realize (run_ok c a) Hrun
      with "[] Ha Hw"). iApply (implement Hsafe).
  Qed.

  Corollary close_result a s rs out t :
    supported -> ModuleRunner.run c a s = (out,t) ->
    args a -∗ store s rs None ==∗ args a ∗ store (close p out t) rs (pending out).
  Proof.
    iIntros (Hsafe Hrun) "Ha Hw".
    iMod (execute a s rs out t Hsafe Hrun with "Ha Hw") as "[$ H]".
    iApply (release_root p γ pool η rs out t with "H").
  Qed.
End Execution.
