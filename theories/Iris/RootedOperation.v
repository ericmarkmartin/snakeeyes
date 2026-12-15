From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Methods Publication ObjectCall.

Section Unary.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation result := (api_result O E).

  (* The argument loan is independent of any successful result, even
     when the implementation returns the very same object. *)
  Definition rooted_operation (action : O -> effect W O E) (entry : binding Σ O result) : iProp Σ :=
    (□ ∀ x w, hold x -∗ runtime w None -∗
      run_effect runtime entry x (action x) w (λ out _, hold x ∗ success_refs hold out))%I.

  Lemma publish_rooted {V} denotes (owns : O -> O -> iProp Σ)
      (publish : binding Σ result V) action entry :
    publication_spec runtime hold denotes owns publish -∗ rooted_operation action entry -∗
    unary_spec runtime (logical_handle hold) action
      (owned_binding denotes owns (publish_binding entry publish)).
  Proof.
    iIntros "#Hpub #Hget !>" (p x w) "[-> Hx] Hw".
    iApply (publish_run runtime hold denotes owns entry publish x (action x) w
      (λ _ _, logical_handle hold x x) with "Hpub").
    iApply (run_effect_wand with "(Hget Hx Hw)"). iIntros (out after _) "[Hx Hv]". by iFrame.
  Qed.
End Unary.
