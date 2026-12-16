From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Loan ScalarLoan StorageRead Realization.

(* A required input and an optional input can have the same handle
   type. Reading the former requires evidence of a present handle and
   restores any linear resource tied to the value it represents. *)
Section Present.
  Context {Σ : gFunctors} {W E A : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : A -> iProp Σ.

  Definition matches (ptr : option A) obj := (⌜ptr = Some obj⌝ : iProp Σ)%I.
  Definition loan ptr obj := (matches ptr obj ∗ hold obj)%I.
  Definition read := storage_read runtime (λ _ (ptr : option A),ptr).

  Theorem implement : ⊢ loan_spec runtime loan hold read.
  Proof.
    iIntros "!>" (ptr obj w) "[-> Hobj] Hw".
    iApply (run_storage_read runtime (λ _ (ptr : option A),ptr) w None (Some obj) obj _ eq_refl
      with "Hw").
    iIntros "Hw". iFrame. iSplit; first done. iIntros "Handle". by iFrame.
  Qed.

  Lemma realize : realizable read.
  Proof. apply realize_storage_read. Qed.
End Present.

Lemma scalar_ok {Σ : gFunctors} {W E A : Type} (runtime : W -> option E -> iProp Σ) :
  ⊢ loan_spec runtime (matches (A:=A)) scalar (read runtime).
Proof.
  iIntros "!>" (ptr obj w) "Hptr Hw".
  iPoseProof (implement runtime scalar $! ptr obj w with "[Hptr] Hw") as "H"; first by iFrame.
  iApply (run_wand with "H"). iIntros (actual) "($ & $ & Hclose & $)".
  iIntros "Ha". iDestruct ("Hclose" with "Ha") as "[$ _]".
Qed.
