From iris.base_logic.lib Require Import ghost_var.
From iris.program_logic Require Import weakestpre adequacy.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership RootList Size Contract Reference.
From SnakeEyes.Palladium Require Import Language Execution Resources Typing TokenAdequacy Decision DecisionWP DecisionTyping.

Section StatePostcondition.
  Context {W Id Slot F Label : Type}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Context (Σ : gFunctors) `{!invGpreS Σ, !ghost_varG Σ (machine_state W Id)}.

  (* At the exit of the only initial frame, agreement with Iris's
     state interpretation identifies the actual post-state. *)
  Theorem decision_state_adequacy (p : decision_process Id Label F) σ
      (φ : outcome Id -> machine_state W Id -> Prop) :
    (∀ `{!invGS Σ} δ, machine_token δ σ -∗
      decision_wp m ask δ p (λ v, ∃ τ, machine_token δ τ ∗ ⌜φ v τ⌝)%I) ->
    adequate (Λ := decision_machine m ask) NotStuck p σ φ.
  Proof. exact (token_adequacy (decision_machine m ask) Σ p σ φ). Qed.
End StatePostcondition.

(* Initialization chooses the ghost names and refinements. Neither
   appears in the operational safety statement. *)
Section Safety.
  Context {W Slot F Label : Type} `{Countable Id}.
  Variable m : runtime_model W Id Slot F.
  Variable ask : Label -> runtime_action W Id bool.
  Variable heap : W -> object_heap Id.
  Context (Σ : gFunctors) `{!invGpreS Σ, !objectsG Σ Id,
    !ghost_varG Σ (machine_state W Id)}.

  Theorem decision_typed_adequacy xs zs tree w (φ : outcome Id -> machine_state W Id -> Prop) :
    (∀ δ, ⊢ |==> ∃ γ extra Γ Q,
      ⌜names Γ = xs⌝ ∗ ⌜decision_typed m ask γ δ heap extra Γ zs tree Q⌝ ∗
      list_roots γ xs ∗ graph_runtime heap γ id extra w None ∗ evidence Γ w ∗
      (∀ after out, graph_runtime heap γ id extra after (pending_error out) -∗
        Q after out -∗ ⌜φ out (after,pending_error out)⌝)) ->
    adequate (Λ := decision_machine m ask) NotStuck (enter xs zs tree) (w,None) φ.
  Proof.
    intros Hinit. apply (decision_state_adequacy m ask Σ). iIntros (Hinv δ) "Ht".
    iApply (decision_update m ask δ).
    iMod (Hinit δ) as (γ extra Γ Q Hnames Htyped) "(Hlocals & Hw & Htypes & Hpost)".
    rewrite -Hnames.
    iPoseProof (decision_sound m ask γ δ heap extra Γ zs tree Q Htyped w
      with "[$Hlocals $Hw $Htypes $Ht]") as "Hwp".
    iModIntro. iApply (decision_wand with "Hwp"). iIntros (out) "H".
    iDestruct "H" as (after) "([Ht Hr] & HQ)".
    iExists (after,pending_error out). iFrame "Ht". by iApply ("Hpost" with "Hr HQ").
  Qed.

End Safety.
