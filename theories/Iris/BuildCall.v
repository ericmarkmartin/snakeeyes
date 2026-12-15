From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Bind.
Require SnakeEyes.Iris.BuildInput.

(* A preliminary check can bypass the entire builder. In that case
   even a linear converter precondition remains with the caller. *)
Definition conditional {Σ : gFunctors} (before after : iProp Σ) (used : bool) :=
  if used then after else before.

(* A physical format and argument stream can admit several logical
   descriptions. The machine reads the projection, without having to
   recover ghost arguments such as an effect promised by a callback. *)
Section Calls.
  Context {Σ : gFunctors} {W O E F V X Y : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable format : F -> X -> iProp Σ.
  Variable source : V -> X -> iProp Σ.
  Variable before after : X -> iProp Σ.
  Variable action : X -> effect W O E.
  Local Notation result := (api_result O E).

  Definition spec (entry : binding Σ (F * V) result) :=
    (□ ∀ f v x w, format f x -∗ source v x -∗ before x -∗ runtime w None -∗
      run_effect runtime entry (f,v) (action x) w
        (λ _ _, format f x ∗ source v x ∗ after x))%I.

  Variable erase : X -> Y.
  Definition read_spec (read : binding Σ (F * V) Y) :=
    (□ ∀ f v x, format f x -∗ source v x -∗ run read (f,v)
      (λ y, ⌜y = erase x⌝ ∗ format f x ∗ source v x))%I.
  Definition make_spec (make : binding Σ Y result) :=
    (□ ∀ x w, before x -∗ runtime w None -∗
      run_effect runtime make (erase x) (action x) w (λ _ _, after x))%I.

  Theorem from_read read make :
    read_spec read -∗ make_spec make -∗ spec (BuildInput.implement read make).
  Proof.
    iIntros "#Hread #Hmake !>" (f v x w) "Hf Hv Hin Hw".
    iApply (run_wand with "(Hread Hf Hv)"). iIntros (y) "(-> & Hf & Hv)".
    iApply (run_effect_wand with "(Hmake Hin Hw)"). iIntros (out final _) "Hout". by iFrame.
  Qed.
End Calls.

Lemma stable {Σ : gFunctors} {W O E F V X : Type}
    (runtime : W -> option E -> iProp Σ) (format : F -> X -> iProp Σ)
    (source : V -> X -> iProp Σ) (action : X -> effect W O E) entry :
  spec runtime format source (λ _, emp) (λ _, emp) action entry ⊣⊢
    BuildInput.spec runtime format source action entry.
Proof.
  iSplit.
  - iIntros "#H !>" (f v x w) "Hf Hv Hw".
    iApply (run_effect_wand with "(H Hf Hv [] Hw)"); first done.
    by iIntros (out final _) "[$ [$ _]]".
  - iIntros "#H !>" (f v x w) "Hf Hv _ Hw".
    iApply (run_effect_wand with "(H Hf Hv Hw)"). iIntros (out final _) "[$ $]".
Qed.
