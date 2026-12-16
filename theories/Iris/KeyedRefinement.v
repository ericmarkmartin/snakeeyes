From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects.
From SnakeEyes.Iris Require Import Contract Effects Keyed.

Section KeyedRefinement.
  Context {Σ : gFunctors} {W O E H K P R : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable key : P -> K -> iProp Σ.
  Variable valid : W -> O -> K -> Prop.
  Implicit Types (source target : O -> K -> effect W R E)
    (entry : binding Σ (H * P) (api_result R E)).

  Lemma run_keyed_as source target entry p q x k w :
    valid w x k ->
    (forall out after, source x k w out after -> target x k w out after) ->
    keyed_spec runtime receiver key valid source entry -∗
    receiver p x -∗ key q k -∗ runtime w None -∗
    run_effect runtime entry (p,q) (target x k) w (λ _ _, receiver p x ∗ key q k)%I.
  Proof.
    iIntros (Hvalid Hrefine) "Hapi Hp Hq Hw".
    iApply (run_keyed _ _ _ _ source entry p q x k w _ Hvalid with "Hapi Hp Hq Hw").
    iIntros (out after Hstep) "Hp Hq Hw". iExists after. iFrame.
    iPureIntro. by apply Hrefine.
  Qed.

  Lemma run_keyed_known source entry p q x k w out after :
    valid w x k ->
    (forall r last, source x k w r last -> r = out /\ last = after) ->
    keyed_spec runtime receiver key valid source entry -∗
    receiver p x -∗ key q k -∗ runtime w None -∗
    run entry (p,q) (λ r, ⌜r = out⌝ ∗ receiver p x ∗ key q k ∗
      runtime after (pending out))%I.
  Proof.
    iIntros (Hvalid Hknown) "Hapi Hp Hq Hw".
    iApply (run_keyed _ _ _ _ source entry p q x k w _ Hvalid with "Hapi Hp Hq Hw").
    iIntros (r last Hstep) "Hp Hq Hw".
    destruct (Hknown r last Hstep) as [-> ->]. by iFrame.
  Qed.

  Lemma keyed_refines source target entry :
    (forall x k w, valid w x k ->
      forall out after, source x k w out after -> target x k w out after) ->
    keyed_spec runtime receiver key valid source entry -∗
    keyed_spec runtime receiver key valid target entry.
  Proof.
    intros Hstep. iIntros "#Hapi !>" (p q x k w Hvalid) "Hp Hq Hw".
    by iApply (run_keyed_as source target entry p q x k w Hvalid (Hstep x k w Hvalid)
      with "Hapi Hp Hq Hw").
  Qed.

  Lemma keyed_equivalent source target entry :
    (forall x k w, valid w x k ->
      forall out after, source x k w out after <-> target x k w out after) ->
    keyed_spec runtime receiver key valid source entry ⊣⊢
    keyed_spec runtime receiver key valid target entry.
  Proof.
    intros Hstep. iSplit; iApply keyed_refines; intros x k w Hvalid out after;
      by apply (Hstep x k w Hvalid).
  Qed.
End KeyedRefinement.
