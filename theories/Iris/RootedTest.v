From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Iris Require Import Contract Realization StorageRead.

Section Branch.
  Context {Σ : gFunctors} {W O E R : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable predicate : W -> O -> bool.

  Definition rooted_test (probe : binding Σ O bool) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗ run probe x
      (λ b, ⌜b = predicate w x⌝ ∗ hold x ∗ runtime w None))%I.

  Definition inspect := storage_read runtime (λ w x, Some (predicate w x)).

  Lemma inspect_ok : ⊢ rooted_test inspect.
  Proof.
    iIntros "!>" (x w) "Hx Hw".
    iExists w,None,(predicate w x). iFrame "Hw". iSplit; first done.
    iIntros "Hw". by iFrame.
  Qed.

  Lemma realize_inspect : realizable inspect.
  Proof. apply realize_storage_read. Qed.

  Variable test : binding Σ O bool.
  Variable yes no : binding Σ O R.

  Definition branch : binding Σ O R.
  Proof.
    refine {| run := λ x Φ, run test x (λ b, run (if b then yes else no) x Φ) |}.
    iIntros (x Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (b) "H".
    by iApply (run_wand with "H Hk").
  Defined.

  Lemma run_branch x w Φ :
    rooted_test test -∗ hold x -∗ runtime w None -∗
    (hold x -∗ runtime w None -∗ run (if predicate w x then yes else no) x Φ) -∗
    run branch x Φ.
  Proof.
    iIntros "#Htest Hx Hw Hk". iApply (run_wand test with "(Htest Hx Hw)").
    by iIntros (b) "(-> & Hx & Hw)"; iApply ("Hk" with "Hx Hw").
  Qed.

  Lemma realize_branch :
    realizable test -> realizable yes -> realizable no -> realizable branch.
  Proof.
    iIntros (Htest Hyes Hno x Φ) "H". iMod (Htest x _ with "H") as ([]) "H".
    - by iApply (Hyes x).
    - by iApply (Hno x).
  Qed.
End Branch.
