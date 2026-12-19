From iris.base_logic.lib Require Import ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects CacheProgram.
From SnakeEyes.Iris Require Import Contract Ownership Loan LoanFrame OptionalObject StorageRead GraphRead
  GraphIndicator Indicator CountedTransition RegisteredReply RegisteredTake Realization.

(* Read the indicator from the same state as the callbacks. A second
   read obtains the class from the exception object's descriptor.
   Neither read exchanges roots or changes the registered state. *)
Section Probe.
  Context {S : Type} `{Countable Id, !objectsG Σ Id, !ghost_varG Σ (S * option Id)}.
  Variable γ : object_names.
  Variable η : gname.
  Definition store (err : option Id) (s : S) := ghost_var η 1 (s,err).
  Definition peek := storage_read store (λ err (_ : unit),Some err).
  Definition entry := loan_binding peek (graph_read γ probe_class).

  Lemma realize : realizable entry.
  Proof. apply realize_loan; [apply realize_storage_read|apply realize_read]. Qed.

  Variable pool : object_heap Id.
  Local Notation current := (registered γ pool η).
  Definition kind (_ : world S Id) := pending_class pool.

  Theorem implement :
    ⊢ occurred_spec current kind (@eq (option Id)) entry.
  Proof.
    iIntros "!>" ([s rs] err) "Hw".
    iDestruct (CountedTransition.pending_live with "Hw") as %Hlive.
    iDestruct "Hw" as "(Hs & Hv & Hroot)".
    iApply (run_storage_read store (λ e (_ : unit),Some e) err s tt err _ eq_refl with "Hv").
    iIntros "Hv".
    have Hclass : probe_class pool err = Some (option_map (pending_class pool) err).
    { destruct err as [x|]; last done. destruct Hlive as (d & Hd).
      by rewrite /probe_class /= /pending_class Hd. }
    iApply (run_graph_read γ probe_class pool _ err _ _ Hclass with "Hs").
    iIntros "Hs". by iFrame.
  Qed.

  Local Notation take := (RegisteredTake.take (S:=S) γ pool η).

  (* Observe the class, take the instance and verify that the next
     observation is empty. The getter moves the occurrence to the
     ordinary ledger. It does not increment the total count. *)
  Theorem inspect s rs err :
    current (s,rs) err -∗ Contract.run entry tt (λ before,
      ⌜before = option_map (pending_class pool) err⌝ ∗
      Contract.run take tt (λ result,
        RegisteredTake.reference γ err result ∗
        Contract.run entry tt (λ after,
          ⌜after = None⌝ ∗ current (s,register rs err) None)))%I.
  Proof.
    iIntros "Hw". iPoseProof implement as "#Hread".
    iApply (run_wand entry with "(Hread Hw)"). iIntros (v) "[$ Hw]".
    iPoseProof (run_take γ pool η s rs err with "Hw") as "H".
    iApply (run_wand take with "H"). iIntros (y) "[$ Hw]".
    by iApply ("Hread" $! (s,register rs err) None with "Hw").
  Qed.
End Probe.

Lemma reserve_branch {Σ : gFunctors} {W E P : Type}
    (runtime : W -> option E -> iProp Σ) (extra : iProp Σ) inspect (entry : binding Σ unit P) :
  indicator_spec runtime inspect entry -∗ indicator_spec (reserved extra runtime) inspect entry.
Proof.
  iIntros "#H !>" (w err) "[Hextra Hw]".
  iApply (run_wand entry with "(H Hw)"). iIntros (v) "[$ Hw]". by iFrame.
Qed.
