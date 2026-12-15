From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects TemporaryKey KeyedTemporary.
From SnakeEyes.Iris Require Import Contract ObjectCall Reference Temporary Keyed
  KeyedTemporary Realization.

(* Eliminate the continuation produced by run_temporary. The first
   absent answer can be reused as the absent final value. The paired
   call and drop are performed only in the other branch. *)
Section Temporary.
  Context {Σ : gFunctors} {A D H V : Type}.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable make : binding Σ A V.
  Variable use : binding Σ D V.
  Variable drop : binding Σ V unit.

  Lemma realize_temporary (arg : H -> D) input (finished : V -> iProp Σ) :
    realizable make -> realizable use -> realizable drop ->
    run make input (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ finished z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗
         run use (arg h) (λ r, ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, finished r))))%I
    ==∗ ∃ r, finished r.
  Proof.
    iIntros (Hmake Huse Hdrop) "H".
    iMod (Hmake input _ with "H") as (v) "[[%Hnone H]|H]".
    - iModIntro. iExists v. by iApply "H".
    - iDestruct "H" as (h _) "[_ H]".
      iMod (Huse (arg h) _ with "H") as (r) "[_ H]".
      iMod (Hdrop v _ with "H") as (_) "H". by iExists r.
  Qed.
End Temporary.

Section Keyed.
  Context {Σ : gFunctors} {W O E I K P Q H V : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : P -> I -> iProp Σ.
  Variable receiver owns : H -> O -> iProp Σ.
  Variable key : Q -> K -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable valid : W -> I -> K -> Prop.
  Variable allowed : W -> O -> K -> Prop.
  Variable first : I -> K -> effect W O E.
  Variable next : O -> K -> effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma execute_keyed (make : binding Σ (P * Q) V) (use : binding Σ (H * Q) V)
      drop p q input k w :
    realizable make -> realizable use -> realizable drop ->
    valid w input k -> ready allowed (λ x, first x k) input k w ->
    keyed_spec runtime argument key valid first (owned_binding denotes owns make) -∗
    keyed_spec runtime receiver key allowed next (owned_binding denotes owns use) -∗
    release_spec runtime denotes owns release drop -∗ object_loan receiver owns test -∗
    argument p input -∗ key q k -∗ runtime w None ==∗
    ∃ v, keyed_post runtime argument owns key denotes first next release p q input k w v.
  Proof.
    iIntros (Hmake Huse Hdrop Hok Hready) "Hmake Huse Hdrop Hloan Hp Hq Hw".
    iPoseProof (run_keyed_temporary runtime argument receiver owns key denotes test valid
      allowed first next release make use drop p q input k w Hok Hready
      with "Hmake Huse Hdrop Hloan Hp Hq Hw") as "H".
    by iApply (realize_temporary denotes test make use drop (λ h, (h,q)) (p,q)
      _ Hmake Huse Hdrop with "H").
  Qed.
End Keyed.
