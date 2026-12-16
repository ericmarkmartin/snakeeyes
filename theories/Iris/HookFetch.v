From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects HookFetch.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan RootedTest RootedOperation
  IteratorAcquisition ExceptionFilter StorageRead Realization.

Section Lookup.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable dict : W -> O -> bool.
  Variable item attr : binding Σ O (api_result O E).
  Variable replace : binding Σ (O * E) E.

  (* A dictionary subclass uses __getitem__. Replace any exception it
     raises. The ordinary attribute path preserves the indicator. *)
  Definition always := storage_read runtime (λ _ (_ : E),Some true).
  Definition checked := checked_binding item always replace.
  Definition entry := branch (inspect runtime dict) checked attr.

  Theorem implement_fetch read get missing :
    loan_operation runtime hold hold read item -∗
    loan_operation runtime hold hold get attr -∗
    explanation_spec runtime hold (λ _,true) missing emp replace -∗
    loan_operation runtime hold hold (select dict read get missing) entry.
  Proof.
    iIntros "#Hi #Ha #Hr !>" (x w) "Hx Hw".
    iApply (run_branch runtime hold dict _ checked attr x w _ with "[] Hx Hw").
    - iApply inspect_ok.
    - iIntros "Hx Hw". unfold select. destruct (dict w x); last by iApply ("Ha" with "Hx Hw").
      iPoseProof (run_checked runtime hold read (λ _,true) missing emp item always
        replace x w with "Hi [] Hr [] Hx Hw") as "H"; last first.
      + iApply (run_wand with "H"). iIntros (out) "H".
        iDestruct "H" as (t Hrun) "[(_ & Hx & Hy) Hw]". iExists t. by iFrame.
      + done.
      + iIntros "!>" (e s) "Hs". iExists s,(Some e),true. iFrame. iSplit; first done.
        by iIntros "$".
  Qed.

  Lemma realize_fetch :
    realizable item -> realizable attr -> realizable replace -> realizable entry.
  Proof.
    intros Hi Ha Hr. apply realize_branch; [apply realize_inspect| |done].
    apply realize_checked; [done|apply realize_storage_read|done].
  Qed.
End Lookup.
