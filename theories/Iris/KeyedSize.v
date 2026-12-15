From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length ContainerSize KeyedSize.
From SnakeEyes.Iris Require Import Contract Effects Realization Keyed ContainerSize.

Section Composition.
  Context {Σ : gFunctors} {W O K A E H P : Type} {maximum : Z}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receive : H -> O -> iProp Σ.
  Variable argument : P -> K -> iProp Σ.
  Variable valid : W -> O -> K -> Prop.
  Variable view : container_view W O maximum.
  Variable kind : container_kind.
  Variable action : O -> K -> effect W A E.
  Variable update : binding Σ (H * P) (api_result A E).
  Variable count : binding Σ H (length_value maximum).

  Definition measure_binding : binding Σ (H * P) (api_result (length_value maximum) E).
  Proof.
    refine {| run := λ a Φ, run update a (λ out, match out with
    | Returned _ => run count a.1 (λ size, Φ (Returned size))
    | Raised e => Φ (Raised e)
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand update with "H").
    iIntros ([reply|e]) "H"; last by iApply "Hk".
    iApply (run_wand count with "H"). iIntros (n) "H". by iApply "Hk".
  Defined.

  Definition can_measure w x key := valid w x key /\ measurable view kind action x key w.

  Lemma implement_measure :
    keyed_spec runtime receive argument valid action update -∗
    container_size_spec view runtime receive kind count -∗
    keyed_spec runtime receive argument can_measure (measure view kind action) measure_binding.
  Proof.
    iIntros "#Hupdate #Hcount !>" (p q x key w [Hvalid Hsize]) "Hp Hq Hw".
    iApply (run_keyed runtime receive argument valid action update p q x key w _ Hvalid
      with "Hupdate Hp Hq Hw").
    iIntros ([reply|e] after Hstep) "Hp Hq Hw"; last by iExists after; iFrame.
    destruct (Hsize _ _ Hstep) as [n Hview].
    iPoseProof ("Hcount" $! p x after n with "[//] Hp Hw") as "H".
    iApply (run_wand count with "H"). iIntros (r) "(-> & Hp & Hw)".
    iExists after. iFrame. iPureIntro. split; last done. by exists reply.
  Qed.

  Lemma realize_measure :
    realizable update -> realizable count -> realizable measure_binding.
  Proof.
    iIntros (Hupdate Hcount [p q] Φ) "H".
    iMod (Hupdate (p,q) _ with "H") as ([reply|e]) "H"; last by iExists (Raised e).
    iMod (Hcount p _ with "H") as (n) "H". by iExists (Returned n).
  Qed.
End Composition.
