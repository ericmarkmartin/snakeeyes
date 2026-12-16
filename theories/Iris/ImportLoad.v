From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects OnError Modules ImportCache
  RelativeNames ImportLevel DirectImport CacheStatus CacheConfirmation.
From SnakeEyes.Iris Require Import Contract Effects Argument Methods Loan OperatorPhase
  ScalarLoan ResultLoan CacheConfirm CacheRetirement SuccessLoan OnError LengthConversion
  Realization RealizeEffects Consumption ImportReview.

Section Loading.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : importer W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation reg := (registry (resolution m)).
  Local Notation release := (release_value (module_ops reg)).
  Local Notation both := (together hold hold).
  Local Notation maybe := (accepted_ref hold).

  Variable announce : binding Σ O (api_result unit E).
  Variable loader : binding Σ O (api_result O E).
  Variable drop : binding Σ O unit.
  Local Notation owned := (λ key x, hold key ∗ hold x)%I.

  (* The absolute name loan survives the audit. Its contents and the
     registry can change before execution of the real import machinery. *)
  Definition loading := dependent_binding (λ key,
    chain_binding announce (reindex_binding loader (λ _ : unit, key))).
  Definition load_entry := on_error_binding loading drop.

  Lemma implement_loading :
    loan_operation runtime hold scalar (audit m) announce -∗
    loan_operation runtime hold hold (find_and_load m) loader -∗
    loan_operation runtime hold hold
      (λ key, chain (audit m key) (λ _,find_and_load m key)) loading.
  Proof.
    iIntros "#Hannounce #Hloader !>" (key w) "Hkey Hw".
    iApply (run_chain runtime announce (reindex_binding loader (λ _ : unit,key)) key
      (audit m key) (λ _,find_and_load m key) w _ _ with "(Hannounce Hkey Hw)").
    - by iIntros (e mid _) "[$ _]".
    - iIntros ([] mid _) "[Hkey _] Hw". by iApply ("Hloader" with "Hkey Hw").
  Qed.

  Lemma implement_load :
    loan_operation runtime hold scalar (audit m) announce -∗
    loan_operation runtime hold hold (find_and_load m) loader -∗
    drop_value_spec runtime hold release drop -∗
    success_loan runtime hold owned (load m) load_entry.
  Proof.
    iIntros "#Hannounce #Hloader #Hdrop".
    iApply (guard_loan runtime hold release drop hold
      (λ key, chain (audit m key) (λ _,find_and_load m key)) loading with "[] Hdrop").
    by iApply (implement_loading with "Hannounce Hloader").
  Qed.

  Lemma realize_load :
    realizable announce -> realizable loader -> realizable drop -> realizable load_entry.
  Proof.
    intros Ha Hl Hd. apply realize_on_error; last done.
    intros key Φ. exact (realize_chain _ _ Ha
      (realize_reindex _ (λ _ : unit,key) Hl) key Φ).
  Qed.

End Loading.


Section Retry.
  Context {Σ : gFunctors} {W O P E : Type}.
  Variable m : importer W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation reg := (registry (resolution m)).
  Local Notation release := (release_value (module_ops reg)).
  Local Notation both := (together hold hold).
  Local Notation maybe := (accepted_ref hold).
  Local Notation owned := (λ key x, hold key ∗ hold x)%I.
  Variable load_entry : binding Σ O (api_result O E).

  Definition retry_entry := dependent_binding (λ a : O * option O,
    match a.2 with
    | Some x => pure_binding (λ _,x)
    | None => reindex_binding load_entry fst
    end).

  Lemma implement_retry :
    success_loan runtime hold owned (load m) load_entry -∗
    success_loan runtime (together hold maybe) (λ a, owned a.1)
      (λ a, retry m a.1 a.2) retry_entry.
  Proof.
    iIntros "#Hload !>" ([key [x|]] w) "[Hkey Hx] Hw".
    - iExists w. by iFrame.
    - by iApply ("Hload" with "Hkey Hw").
  Qed.

  Lemma realize_retry :
    realizable load_entry -> realizable retry_entry.
  Proof.
    intros Hr [key [x|]] Φ.
    - iIntros "H". by iExists (Returned x).
    - exact (Hr key Φ).
  Qed.
End Retry.
