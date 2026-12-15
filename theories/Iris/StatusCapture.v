From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Reference.

(* Ignore a status value and take the pending indicator immediately.
   The postcondition keeps the full transition witness and any resources
   returned by the operation, including effects of callbacks. *)
Section Capture.
  Context {Σ : gFunctors} {W E A T V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable reference : option E -> V -> iProp Σ.
  Variable action : effect W T E.
  Variable returned : api_result T E -> W -> iProp Σ.

  Definition captured w v : iProp Σ :=
    (∃ out after, ⌜action w out after⌝ ∗ returned out after ∗
      reference (pending out) v ∗ runtime after None)%I.

  Lemma run_capture (entry : binding Σ A (api_result T E)) arg take w :
    run_effect runtime entry arg action w returned -∗
    take_spec runtime reference take -∗
    run entry arg (λ _, run take tt (captured w)).
  Proof.
    iIntros "H #Htake". iApply (run_wand entry with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hresources Hw]".
    iApply (run_wand with "(Htake Hw)"). iIntros (v) "[Href Hw]".
    iExists out, after. by iFrame.
  Qed.
End Capture.
