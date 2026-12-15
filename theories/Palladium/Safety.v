From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership RootList Size.
From SnakeEyes.Palladium Require Import Language Execution Resources Typing.

(* Initialization chooses the ghost names and refinements. Neither
   appears in the operational safety statement. *)
Section Safety.
  Context {W Slot F : Type} `{Countable Id}.
  Variable m : runtime_model W Id Slot F.
  Variable heap : W -> object_heap Id.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.

  Theorem typed_adequacy xs body w (φ : outcome Id -> Prop) :
    (∀ δ, ⊢ |==> ∃ γ extra Γ Q,
      ⌜names Γ = xs⌝ ∗ ⌜typed m γ δ heap extra Γ body Q⌝ ∗
      list_roots γ xs ∗ graph_runtime heap γ id extra w None ∗ evidence Γ w ∗
      (∀ after out, Q after out -∗ ⌜φ out⌝)) ->
    adequate (Λ := palladium m) NotStuck (Running xs body) (w,None) (λ out _, φ out).
  Proof.
    intros Hinit. apply (program_adequacy m Σ). iIntros (Hinv δ) "Ht".
    iApply (program_update m δ).
    iMod (Hinit δ) as (γ extra Γ Q Hnames Htyped) "(Hlocals & Hw & Htypes & Hpost)".
    rewrite -Hnames.
    iPoseProof (typed_sound m γ δ heap extra Γ body Q Htyped w
      with "[$Hlocals $Hw $Htypes $Ht]") as "Hwp".
    iModIntro. iApply (program_wand with "Hwp"). iIntros (out) "H".
    iDestruct "H" as (after) "[_ HQ]". by iApply "Hpost".
  Qed.
End Safety.
