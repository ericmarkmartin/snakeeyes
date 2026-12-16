From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Loan StorageRead Realization.

(* Resolve a loan using the initial world. The inner action may then
   change that world, even replacing the field used to choose the loan.
   Returning the loan must still restore the original input. *)
Section Snapshot.
  Context {Σ : gFunctors} {W A K B E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable part : K -> iProp Σ.
  Variable output : B -> iProp Σ.
  Variable select : W -> A -> K.
  Variable resolve : binding Σ A K.
  Variable call : binding Σ K (api_result B E).

  Definition selection (reader : binding Σ A K) :=
    (□ ∀ a w,input a -∗ runtime w None -∗
      run reader a (λ k,⌜k = select w a⌝ ∗ part k ∗ (part k -∗ input a) ∗ runtime w None))%I.

  Theorem implement step :
    selection resolve -∗ loan_operation runtime part output step call -∗
    loan_operation runtime input output (λ a w,step (select w a) w) (loan_binding resolve call).
  Proof.
    iIntros "#Hread #Hcall !>" (a s) "Ha Hw".
    iApply (run_wand resolve with "(Hread Ha Hw)").
    iIntros (k) "(-> & Hk & Hback & Hw)".
    iApply (run_wand call with "(Hcall Hk Hw)"). iIntros (out) "H".
    iDestruct "H" as (t Hstep) "[[Hk Hr] Hw]".
    iExists t. iFrame. iSplit; first done. by iApply "Hback".
  Qed.

  Definition snapshot := storage_read runtime (λ w a,Some (select w a)).

  Lemma snapshot_ok :
    (∀ a s,input a -∗ runtime s None -∗
       part (select s a) ∗ (part (select s a) -∗ input a) ∗ runtime s None) ->
    ⊢ selection snapshot.
  Proof.
    intros Hpart. iIntros "!>" (a w) "Ha Hw".
    iApply (run_storage_read runtime (λ s x,Some (select s x)) w None a (select w a)
      _ eq_refl with "Hw").
    iIntros "Hw". iSplit; first done. by iApply (Hpart with "Ha Hw").
  Qed.
End Snapshot.
