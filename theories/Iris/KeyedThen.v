From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Keyed.

(* Reuse the same receiver and key for a second call after any success.
   The intermediate world, including callbacks in either argument's
   implementation, must establish the second call's precondition. *)
Section Composition.
  Context {Σ : gFunctors} {W O E H K P A B : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable key : P -> K -> iProp Σ.
  Variable allowed next : W -> O -> K -> Prop.
  Variable first : O -> K -> effect W A E.
  Variable second : O -> K -> effect W B E.

  Definition keyed_then x k := chain (first x k) (λ _, second x k).
  Definition combined_post p q x k w out :=
    (receiver p x ∗ key q k ∗
      ∃ after, ⌜keyed_then x k w out after⌝ ∗ runtime after (pending out))%I.

  Lemma run_keyed_then call follow p q x k w :
    allowed w x k -> (∀ a mid, first x k w (Returned a) mid -> next mid x k) ->
    keyed_spec runtime receiver key allowed first call -∗
    keyed_spec runtime receiver key next second follow -∗
    receiver p x -∗ key q k -∗ runtime w None -∗
    run call (p,q) (λ out, match out with
      | Returned _ => run follow (p,q) (combined_post p q x k w)
      | Raised e => combined_post p q x k w (Raised e)
      end).
  Proof.
    iIntros (Hallowed Hnext) "#Hcall #Hfollow Hp Hq Hw".
    iApply (run_keyed runtime receiver key allowed first call p q x k w _ Hallowed
      with "Hcall Hp Hq Hw"). iIntros (out mid Hfirst) "Hp Hq Hw".
    destruct out as [a|e].
    - iApply (run_keyed runtime receiver key next second follow p q x k mid _ (Hnext _ _ Hfirst)
        with "Hfollow Hp Hq Hw"). iIntros (out after Hsecond) "Hp Hq Hw".
      rewrite /combined_post. iFrame "Hp Hq". iExists after.
      iFrame. iPureIntro. by exists (Returned a),mid.
    - rewrite /combined_post. iFrame "Hp Hq". iExists mid.
      iFrame. iPureIntro. by exists (Raised e),mid.
  Qed.
End Composition.
