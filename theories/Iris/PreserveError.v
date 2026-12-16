From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects PreserveError.
From SnakeEyes.Iris Require Import Contract Effects Loan ScalarLoan OnFailure Realization.

Section Cleanup.
  Context {Σ : gFunctors} {W A E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable saved : E -> iProp Σ.
  Variable input : A -> iProp Σ.
  Variable save : E -> W -> W -> Prop.
  Variable finish : E -> option E -> W -> E -> W -> Prop.
  Variable cleanup : A -> effect W unit E.
  Variable take : binding Σ E unit.
  Variable call : binding Σ A (api_result unit E).
  Variable merge : binding Σ (E * option E) E.

  Definition save_spec : iProp Σ :=
    (□ ∀ old w,runtime w (Some old) -∗
      run take old (λ _,∃ u,⌜save old w u⌝ ∗ saved old ∗ runtime u None))%I.

  Definition finish_spec : iProp Σ :=
    (□ ∀ old err w,saved old -∗ runtime w err -∗
      run merge (old,err) (λ e,∃ t,⌜finish old err w e t⌝ ∗ runtime t (Some e)))%I.

  Definition handler : binding Σ (A * E) E.
  Proof.
    refine {| run := λ a Φ, run take a.2 (λ _,run call a.1 (λ out,
      run merge (a.2,pending out) Φ)) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand take with "H"). iIntros (_) "H".
    iApply (run_wand call with "H"). iIntros (out) "H".
    by iApply (run_wand merge with "H Hk").
  Defined.

  Theorem implement_handler :
    save_spec -∗ loan_operation runtime input scalar cleanup call -∗ finish_spec -∗
    handler_spec runtime input (λ a,preserve save (cleanup a) finish) handler.
  Proof.
    iIntros "#Htake #Hcall #Hmerge !>" (a old w) "Ha Hw".
    iApply (run_wand take with "(Htake Hw)"). iIntros (_) "H".
    iDestruct "H" as (u Hsaved) "[Hold Hw]".
    iApply (run_wand call with "(Hcall Ha Hw)"). iIntros (out) "H".
    iDestruct "H" as (v Hcleanup) "[[Ha _] Hw]".
    iApply (run_wand merge with "(Hmerge Hold Hw)"). iIntros (e) "H".
    iDestruct "H" as (t Hmerge) "Hw". iExists t. iFrame.
    iPureIntro. by exists u,out,v.
  Qed.

  Lemma realize_handler :
    realizable take -> realizable call -> realizable merge -> realizable handler.
  Proof.
    iIntros (Htake Hcall Hmerge [a old] Φ) "H".
    iMod (Htake old _ with "H") as (_) "H".
    iMod (Hcall a _ with "H") as (out) "H".
    iApply (Hmerge (old,pending out) Φ with "H").
  Qed.
End Cleanup.
