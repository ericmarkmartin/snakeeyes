From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Bind Publication Reference Temporary LengthConversion
  ScalarLoan ProductDrop Realization.

Section Transfer.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation owned := (logical_handle hold).

  Lemma loan : ⊢ object_loan owned owned scalar.
  Proof. iIntros "!>" (h x) "H". iFrame. by iIntros "$". Qed.

  (* A missing result is not a Python object. Its release performs
     no operation, even when an exception is already pending. *)
  Lemma release action drop :
    drop_value_spec runtime hold action drop -∗
    release_spec runtime (@eq (option O)) owned action (opt drop).
  Proof.
    iIntros "#Hdrop !>" (ptr [obj|] w err) "Hptr Hw".
    - iDestruct "Hptr" as (h ->) "[-> Hx]". by iApply ("Hdrop" with "Hx Hw").
    - iDestruct "Hptr" as %->. iExists w. by iFrame.
  Qed.
End Transfer.

Section Call.
  Context {Σ : gFunctors} {A B O : Type}.
  Variable make : binding Σ A (option O).
  Variable use : binding Σ B (option O).
  Variable drop : binding Σ (option O) unit.
  Variable argument : A -> O -> B.

  (* Keep the second result across the release even if it denotes the
     same object. The second call may itself return an absent handle. *)
  Definition entry := dispatch (λ a,invoke make a (λ c,
    match c with
    | None => finish None
    | Some obj => invoke use (argument a obj) (λ r,invoke drop c (λ _,finish r))
    end)).

  Lemma start a (Φ : option O -> iProp Σ) :
    run make a (λ v,
      (⌜v = None⌝ ∗ ∀ z,⌜z = None⌝ -∗ Φ z) ∨
      (∃ h,⌜v = Some h⌝ ∗ scalar h ∗
        run use (argument a h) (λ r,⌜∃ value,r = value⌝ ∗ run drop v (λ _,Φ r))))%I -∗
    run entry a Φ.
  Proof.
    iIntros "H". iApply (run_wand make with "H"). iIntros (v) "[[-> Hnull]|H]".
    - by iApply "Hnull".
    - iDestruct "H" as (h ->) "[_ H]".
      iApply (run_wand use with "H"). by iIntros (r) "[_ $]".
  Qed.

  Lemma realize : realizable make -> realizable use -> realizable drop -> realizable entry.
  Proof.
    iIntros (Hm Hu Hd a Φ) "H".
    iMod (Hm a _ with "H") as ([h|]) "H"; last by iExists None.
    iMod (Hu (argument a h) _ with "H") as (r) "H".
    iMod (Hd (Some h) _ with "H") as ([]) "H". by iExists r.
  Qed.
End Call.
