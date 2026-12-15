From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.

(* A borrowed result must denote the right object in the world left
   by the operation. This also admits raw nullable handles, with no
   ownership claim on the pointed-to storage. *)
Section Observation.
  Context {Σ : gFunctors} {W H A V R E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable input : H -> A -> iProp Σ.
  Variable valid : W -> A -> Prop.
  Variable action : A -> effect W R E.
  Variable denotes : W -> api_result R E -> V -> Prop.

  Definition observed_post h a w v : iProp Σ :=
    (input h a ∗ ∃ out after, ⌜action a w out after⌝ ∗ ⌜denotes after out v⌝ ∗
       runtime after (pending out))%I.

  Definition observation_spec (api : binding Σ H V) : iProp Σ :=
    (□ ∀ h a w, ⌜valid w a⌝ -∗ input h a -∗ runtime w None -∗
       run api h (observed_post h a w))%I.

  Lemma observed_known api h a w out after :
    valid w a -> (∀ r w', action a w r w' -> r = out ∧ w' = after) ->
    observation_spec api -∗ input h a -∗ runtime w None -∗
    run api h (λ v, input h a ∗ ⌜denotes after out v⌝ ∗ runtime after (pending out))%I.
  Proof.
    iIntros (Hvalid Hknown) "#Hapi Hi Hw".
    iPoseProof ("Hapi" with "[] Hi Hw") as "H"; first done.
    iApply (run_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (r w' Hstep) "[Hv Hw]". destruct (Hknown _ _ Hstep) as [-> ->].
    by iFrame.
  Qed.
End Observation.

Lemma observe_unary {Σ W H A R E} (runtime : W -> option E -> iProp Σ)
    (input : H -> A -> iProp Σ) (action : A -> effect W R E)
    (entry : binding Σ H (api_result R E)) :
  observation_spec runtime input (λ _ _, True%type) action (λ _ out v, v = out) entry ⊣⊢
  unary_spec runtime input action entry.
Proof.
  iSplit.
  - iIntros "#H !>" (h a w) "Hi Hw".
    iPoseProof ("H" with "[] Hi Hw") as "Hcall"; first done.
    iApply (run_wand with "Hcall"). iIntros (v) "[Hi Hpost]".
    iDestruct "Hpost" as (out after Hstep ->) "Hw". iExists after. by iFrame.
  - iIntros "#H !>" (h a w _) "Hi Hw".
    iApply (run_wand with "(H Hi Hw)"). iIntros (v) "Hpost".
    iDestruct "Hpost" as (after Hstep) "[$ Hw]". iExists v, after. by iFrame.
Qed.
