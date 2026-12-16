From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Methods Loan Realization.

Section Scratch.
  Context {Σ : gFunctors} {P A : Type}.
  Variable space : P -> iProp Σ.
  Variable reserve : binding Σ unit P.
  Variable retire : binding Σ P unit.

  Definition workspace := (□ run reserve tt space)%I.
  Definition disposal := (□ ∀ p, space p -∗ run retire p (λ _, emp))%I.

  (* A local cell has no visible lifetime outside this binding. Its
     contents must be returned to a state acceptable to retire, even
     if the worker raised. *)
  Definition with_scratch {R} (work : binding Σ (A * P) R) : binding Σ A R.
  Proof.
    refine {| run := λ a Φ, run reserve tt (λ p,
      run work (a,p) (λ r, run retire p (λ _, Φ r))) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (p) "H".
    iApply (run_wand with "H"). iIntros (r) "H". iApply (run_wand with "H").
    iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_scratch {R} (work : binding Σ (A * P) R) :
    realizable reserve -> realizable work -> realizable retire -> realizable (with_scratch work).
  Proof.
    iIntros (Hr Hw Hd a Φ) "H". iMod (Hr tt _ with "H") as (p) "H".
    iMod (Hw (a,p) _ with "H") as (r) "H". iMod (Hd p _ with "H") as (_) "H".
    by iExists r.
  Qed.

  Context {W E B : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable live : B -> iProp Σ.

  Definition local_input (pair : A * P) := (input pair.1 ∗ space pair.2)%I.

  Theorem implement_scratch (action : A -> effect W B E) work :
    workspace -∗ disposal -∗
    loan_operation runtime local_input live (λ a, action a.1) work -∗
    loan_operation runtime input live action (with_scratch work).
  Proof.
    iIntros "#Hr #Hd #Hw !>" (a w) "Ha Hstate".
    iApply (run_wand reserve with "Hr"). iIntros (p) "Hp".
    iApply (run_wand work with "(Hw [Ha Hp] Hstate)"); first by iFrame.
    iIntros (r) "H". iDestruct "H" as (after Hstep) "[[[Ha Hp] Hy] Hstate]".
    iApply (run_wand retire with "(Hd Hp)"). iIntros (_) "_".
    iExists after. by iFrame.
  Qed.
End Scratch.
