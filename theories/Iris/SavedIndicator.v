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

(* One action with a normal return, possibly under a precondition on
   the initial world. Its linear postcondition crosses restoration.
   The logical reference can also justify storing the raw saved value. *)
Section Cleared.
  Context {Σ : gFunctors} {W E A B V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable release : option E -> E -> W -> W -> Prop.
  Variable reference : option E -> V -> iProp Σ.
  Variable take : binding Σ unit V.
  Variable put : binding Σ V unit.
  Variable body : binding Σ A B.

  Lemma run_cleared (valid : V -> Prop) a w saved (post : W -> iProp Σ) :
    take_spec runtime reference take -∗ replace_spec runtime reference release put -∗
    (∀ v,reference saved v -∗ ⌜valid v⌝) -∗
    runtime w saved -∗
    (runtime w None -∗ run body a (λ _,∃ t,post t ∗ runtime t None)) -∗
    run take tt (λ v, ⌜valid v⌝ ∗ run body a (λ _,run put v
      (λ _,∃ t,post t ∗ runtime t saved)))%I.
  Proof.
    iIntros "#Htake #Hput Hvalid Hw Hbody".
    iApply (run_wand take with "(Htake Hw)"). iIntros (v) "[Hv Hw]".
    iDestruct ("Hvalid" with "Hv") as %Hv. iSplit; first done.
    iApply (run_wand body with "(Hbody Hw)"). iIntros (_) "H".
    iDestruct "H" as (t) "[Hpost Hw]".
    iApply (run_wand put with "(Hput Hv Hw)"). iIntros (_) "H".
    iDestruct "H" as (u Hu) "Hw". simpl in Hu. subst u. iExists t. by iFrame.
  Qed.
End Cleared.
