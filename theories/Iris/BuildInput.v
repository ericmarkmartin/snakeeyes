From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Bind.

(* A format and a typed argument source determine one logical input.
   Py_VaBuildValue reads a copy, so the source is returned even when
   construction fails. Extra input loans also survive this operation. *)
Section Unit.
  Context {Σ : gFunctors} {W E O X F V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable format : F -> X -> iProp Σ.
  Variable source : V -> X -> iProp Σ.
  Variable action : X -> effect W O E.
  Local Notation result := (api_result O E).

  Definition spec (entry : binding Σ (F * V) result) :=
    (□ ∀ f v x w, format f x -∗ source v x -∗ runtime w None -∗
      run_effect runtime entry (f,v) (action x) w (λ _ _, format f x ∗ source v x))%I.

  Definition read_spec (read : binding Σ (F * V) X) :=
    (□ ∀ f v x, format f x -∗ source v x -∗ run read (f,v) (λ y,
      ⌜y = x⌝ ∗ format f x ∗ source v x))%I.

  Definition make_spec (make : binding Σ X result) :=
    (□ ∀ x w, runtime w None -∗ run_effect runtime make x (action x) w (λ _ _, emp))%I.

  Definition implement (read : binding Σ (F * V) X) (make : binding Σ X result) :=
    dispatch (λ a, invoke read a (λ x, invoke make x finish)).

  Theorem from_read read make :
    read_spec read -∗ make_spec make -∗ spec (implement read make).
  Proof.
    iIntros "#Hread #Hmake !>" (f v x w) "Hf Hv Hw".
    iApply (run_wand with "(Hread Hf Hv)"). iIntros (y) "(-> & Hf & Hv)".
    iApply (run_effect_wand with "(Hmake Hw)"). iIntros (out after _) "_". by iFrame.
  Qed.

  Lemma observe entry f v x w (P : O -> W -> Prop) :
    (forall y after, action x w (Returned y) after -> P y after) ->
    spec entry -∗ format f x -∗ source v x -∗ runtime w None -∗
    run_effect runtime entry (f,v) (action x) w (λ out after,
      format f x ∗ source v x ∗
      ⌜match out with Returned y => P y after | Raised _ => True end⌝).
  Proof.
    iIntros (Hok) "#Hapi Hf Hv Hw".
    iApply (run_effect_wand with "(Hapi Hf Hv Hw)"). iIntros ([y|e] after H) "[$ $]".
    by iPureIntro; apply Hok.
  Qed.
End Unit.
