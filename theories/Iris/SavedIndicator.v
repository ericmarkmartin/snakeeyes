From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects SavedIndicator.
From SnakeEyes.Iris Require Import Contract Bind Effects Reference.

Section Saved.
  Context {Σ : gFunctors} {W E A X V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable release : option E -> E -> W -> W -> Prop.
  Variable inputs : A -> X -> iProp Σ.
  Variable action : X -> effect W unit E.

  Definition post a x saved w :=
    (inputs a x ∗ ∃ after, ⌜preserving release (action x) saved w after⌝ ∗ runtime after saved)%I.

  Definition spec (entry : binding Σ A unit) :=
    (□ ∀ a x saved w, inputs a x -∗ runtime w saved -∗
      run entry a (λ _, post a x saved w))%I.

  Variable reference : option E -> V -> iProp Σ.
  Variable take : binding Σ unit V.
  Variable put : binding Σ V unit.
  Variable body : binding Σ A (api_result unit E).

  Definition implement :=
    dispatch (λ a, invoke take tt (λ v, invoke body a (λ _, invoke put v finish))).

  Definition body_spec :=
    (□ ∀ a x w, inputs a x -∗ runtime w None -∗
      run_effect runtime body a (action x) w (λ _ _, inputs a x))%I.

  Theorem from_services :
    take_spec runtime reference take -∗ replace_spec runtime reference release put -∗
    body_spec -∗ spec implement.
  Proof.
    iIntros "#Htake #Hput #Hbody !>" (a x saved w) "Hin Hw".
    iApply (run_wand with "(Htake Hw)"). iIntros (v) "[Hv Hw]".
    iApply (run_wand with "(Hbody Hin Hw)"). iIntros (out) "H".
    iDestruct "H" as (mid Hrun) "[Hin Hw]".
    iApply (run_wand with "(Hput Hv Hw)"). iIntros ([]) "H".
    iDestruct "H" as (after Hput) "Hw". iFrame "Hin". iExists after.
    iFrame. iPureIntro. by exists out,mid.
  Qed.

  (* Taking the indicator after the call returns the original exception
     identity, with ownership, in the state left by cleanup. *)
  Lemma take_after entry a x saved w :
    spec entry -∗ take_spec runtime reference take -∗ inputs a x -∗ runtime w saved -∗
    run entry a (λ _, run take tt (λ v, inputs a x ∗ reference saved v ∗
      ∃ after, ⌜preserving release (action x) saved w after⌝ ∗ runtime after None)).
  Proof.
    iIntros "#Hentry #Htake Hin Hw".
    iApply (run_wand with "(Hentry Hin Hw)"). iIntros (_) "[Hin H]".
    iDestruct "H" as (after Hrun) "Hw". iApply (run_wand with "(Htake Hw)").
    iIntros (v) "[$ Hw]". iFrame "Hin". iExists after. by iFrame.
  Qed.
End Saved.
