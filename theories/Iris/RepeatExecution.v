From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace RepeatCall.
From SnakeEyes.Iris Require Import Contract Reference Realization ReuseInput RepeatCall.

Section Execution.
  Context {Σ : gFunctors} {W O E H V A : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable keep : iProp Σ.
  Variable valid : W -> Prop.
  Variable action : effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable call : binding Σ A V.
  Variable arg : A.
  Variable drop : binding Σ V unit.

  Lemma realize_twice w :
    ready_again action valid w -> realizable call -> realizable drop ->
    repeatable runtime owns denotes keep valid action call arg -∗
    release_spec runtime denotes owns release drop -∗ owned_test owns test -∗
    keep -∗ runtime w None ==∗ ∃ v, post runtime owns denotes keep action release w v.
  Proof.
    iIntros (Hready Hcall Hdrop) "Hfn Hfree Htest Hkeep Hw".
    iPoseProof (run_twice runtime owns denotes test keep valid action release
      call arg w drop Hready with "Hfn Hfree Htest Hkeep Hw") as "H".
    iMod (Hcall arg _ with "H") as (v) "[[%Hnull H]|H]".
    - iExists v. by iApply ("H" with "[//]").
    - iDestruct "H" as (h Hv) "[_ H]".
      iMod (Hcall arg _ with "H") as (r) "[_ H]".
      iMod (Hdrop v _ with "H") as (_) "H". by iExists r.
  Qed.

  Theorem repeat_exact w out after :
    ready_again action valid w -> realizable call -> realizable drop ->
    effect_at (twice action release) w out after ->
    repeatable runtime owns denotes keep valid action call arg -∗
    release_spec runtime denotes owns release drop -∗ owned_test owns test -∗
    keep -∗ runtime w None ==∗ keep ∗ ∃ v, owned_result runtime denotes owns out after v.
  Proof.
    iIntros (Hready Hcall Hdrop Htrace) "Hfn Hfree Htest Hkeep Hw".
    iMod (realize_twice w Hready Hcall Hdrop with "Hfn Hfree Htest Hkeep Hw") as (v) "[$ H]".
    iDestruct "H" as (x last Hstep) "H".
    destruct (proj1 (Htrace x last) Hstep) as [-> ->]. by iExists v.
  Qed.
End Execution.
