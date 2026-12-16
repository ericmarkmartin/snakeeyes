From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects.

(* Change a relation at the actual starting world. This supports a
   specialization justified by the receiver's current contents even
   when a later call can change those contents. *)
Section Consequence.
  Context {Σ : gFunctors} {W E A B : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable entry : binding Σ A (api_result B E).
  Variable a : A.
  Variable left right : effect W B E.
  Variable w : W.
  Variable Q : api_result B E -> W -> iProp Σ.

  Lemma run_effect_weaken :
    (∀ out after, left w out after -> right w out after) ->
    run_effect runtime entry a left w Q -∗ run_effect runtime entry a right w Q.
  Proof.
    iIntros (Himp) "H". iApply (run_wand with "H").
    iIntros (out) "H". iDestruct "H" as (after Hstep) "[Hq Hw]".
    iExists after. iFrame. by iPureIntro; apply Himp.
  Qed.
End Consequence.

Lemma run_effect_equiv {Σ : gFunctors} {W E A B : Type}
    (runtime : W -> option E -> iProp Σ) (entry : binding Σ A (api_result B E))
    a (left right : effect W B E) w Q :
  (∀ out after, left w out after <-> right w out after) ->
  run_effect runtime entry a left w Q ⊣⊢ run_effect runtime entry a right w Q.
Proof.
  intros Heq. iSplit; iApply run_effect_weaken; intros out after; by apply Heq.
Qed.
