From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract.

Section CollectionCall.
  Context {Σ : gFunctors} {W O E H : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable valid : W -> O -> Prop.
  Variable action : O -> effect W O E.

  Definition collection_spec (entry : binding Σ H (api_result O E)) : iProp Σ :=
    (□ ∀ p x w, ⌜valid w x⌝ -∗ receiver p x -∗ runtime w None -∗
      run entry p (unary_post runtime receiver action p x w))%I.

  Variable mutable : W -> O -> Prop.
  Variable clear : O -> W -> W -> Prop.

  Definition clear_spec (entry : binding Σ H unit) : iProp Σ :=
    (□ ∀ p x w, ⌜mutable w x⌝ -∗ receiver p x -∗ runtime w None -∗
      run entry p (λ _, receiver p x ∗ ∃ after, ⌜clear x w after⌝ ∗ runtime after None))%I.

  Definition cleared x w out after := ∃ mid, clear x w mid ∧ action x mid out after.

  (* Dropping entries can run finalizers that add new entries. The next
     operation sees the world after those finalizers have run. *)
  Lemma run_after_clear drop next p x w :
    mutable w x -> (∀ mid, clear x w mid -> valid mid x) ->
    clear_spec drop -∗ collection_spec next -∗ receiver p x -∗ runtime w None -∗
    run drop p (λ _, run next p (unary_post runtime receiver cleared p x w)).
  Proof.
    iIntros (Hok Hvalid) "#Hdrop #Hnext Hp Hw".
    iApply (run_wand with "(Hdrop [//] Hp Hw)"). iIntros (_) "[Hp H]".
    iDestruct "H" as (mid Hclear) "Hw".
    iPoseProof ("Hnext" with "[] Hp Hw") as "H"; first by iPureIntro; apply Hvalid.
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "[Hp Hw]". iExists after. iFrame.
    iPureIntro. by exists mid.
  Qed.
End CollectionCall.
