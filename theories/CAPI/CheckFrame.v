From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ExtendedStages.
From SnakeEyes.Iris Require Import Contract Ownership LoanFrame RequiredResult.
From SnakeEyes.CAPI Require Import Binding Reference Exception OptionalObject HandleTable
  HandleLoan ExtendedExport.

(* Reserving caller resources alongside the runtime does not change
   the error protocol. These rules do not assume the frame is persistent. *)
Section Frame.
  Context `{!refinedcG Σ} {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable extra : iProp Σ.
  Local Notation state := (reserved extra runtime).

  Lemma occurred kind api :
    occurred_spec runtime kind api -∗ occurred_spec state kind api.
  Proof.
    iIntros "#H !>" (w err) "[Hextra Hw]".
    iApply (wp_wand with "(H Hw)"). iIntros (v) "[$ Hw]". by iFrame.
  Qed.

  Lemma indicator kind :
    test_indicator runtime kind -∗ test_indicator state kind.
  Proof.
    iIntros "#H !>" (w e) "[Hextra Hw]".
    iDestruct ("H" with "Hw") as "[$ Hw]". by iFrame.
  Qed.

  Lemma report {V K} (denotes : V -> option K -> Prop) missing entry :
    report_spec entry runtime denotes missing -∗ report_spec entry state denotes missing.
  Proof.
    iIntros "#H !>" (w) "[Hextra Hw]".
    iApply (run_wand entry with "(H Hw)"). iIntros (v) "[$ Hr]".
    iDestruct "Hr" as (e t Hstep) "Hw". iExists e,t. by iFrame.
  Qed.

  Lemma reply {O} (owned : loc -> O -> iProp Σ) out w v :
    new_ref_result state owned out w v ⊣⊢ extra ∗ new_ref_result runtime owned out w v.
  Proof. destruct out; iSplit; iIntros "[H1 [H2 H3]]"; by iFrame. Qed.

  Lemma pointer `{Countable Id, !objectsG Σ Id} (tab : table Id) γ :
    checkable tab γ runtime -∗ checkable tab γ state.
  Proof.
    iIntros "#H !>" (w x) "Hx [Hextra Hw]".
    iDestruct ("H" with "Hx Hw") as "($ & $ & Hw)". by iFrame.
  Qed.

  Lemma link {O : Type} receiver (valid : W -> request O -> Prop) resolve optional
      (runner : binding Σ (request O) (api_result (option O) E)) give api :
    links runtime receiver valid resolve optional runner give api -∗
    links state receiver valid resolve optional runner give api.
  Proof.
    iIntros "#H !>" (a x s Φ Hv) "Ha [Hextra Hw] Hk".
    iApply ("H" with "[//] Ha Hw"). iIntros "Ha Hw".
    by iApply ("Hk" with "Ha [Hextra Hw]"); iFrame.
  Qed.
End Frame.
