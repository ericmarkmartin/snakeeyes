From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Text Codecs StringFormat FormattedObjects.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall.

Section Formatting.
  Context {Σ : gFunctors} {W O E P A : Type}.
  Variable m : codec_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable source : P -> text -> iProp Σ.
  Variable before after : A -> P -> iProp Σ.

  Definition spec which (entry : binding Σ (P * P * A) (api_result O E)) : iProp Σ :=
    (□ ∀ p q args fmt pat value w, ⌜parse fmt = Some pat⌝ -∗
      source p fmt -∗ source q value -∗ before args q -∗ runtime w None -∗
      run_effect runtime entry (p,q,args) (construct m which pat value) w
        (λ _ _, source p fmt ∗ source q value ∗ after args q))%I.

  Lemma run_known which entry p q args fmt pat value w :
    parse fmt = Some pat ->
    spec which entry -∗ source p fmt -∗ source q value -∗ before args q -∗ runtime w None -∗
    run_effect runtime entry (p,q,args) (construct m which pat value) w
      (λ out final, source p fmt ∗ source q value ∗ after args q ∗
        ⌜match out with Returned obj => contents m which pat value final obj | Raised _ => True end⌝)%I.
  Proof.
    iIntros (Hfmt) "#Hapi Hp Hq Hargs Hw".
    iPoseProof ("Hapi" $! p q args fmt pat value w with "[//] Hp Hq Hargs Hw") as "H".
    iApply (run_effect_wand with "H"). iIntros ([obj|e] final Hout) "($ & $ & $)".
    iPureIntro. exact (built _ _ _ _ _ _ _ Hout).
  Qed.
End Formatting.

(* Discard a constructor result and take its pending error, if any.
   Null release is harmless and preserves the raised exception. *)
Section Check.
  Context {Σ : gFunctors} {W O E H V A : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable owned : H -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable error : option E -> V -> iProp Σ.

  Definition checked (action : effect W O E) w (loans : iProp Σ) z : iProp Σ :=
    (loans ∗ ∃ out mid final,
      ⌜action w out mid ∧
        match out with
        | Returned obj => release obj None mid final
        | Raised _ => final = mid
        end⌝ ∗ error (pending out) z ∗ runtime final None)%I.

  Lemma run_check (make : binding Σ A V) drop take input action w loans :
    run_effect runtime (owned_binding denotes owned make) input action w (λ _ _, loans) -∗
    release_spec runtime denotes owned release drop -∗ take_spec runtime error take -∗
    run make input (λ v, run drop v (λ _, run take tt (checked action w loans))).
  Proof.
    iIntros "H #Hdrop #Htake".
    iApply (run_wand make with "H"). iIntros (v) "H".
    iDestruct "H" as (out) "[Href H]".
    iDestruct "H" as (mid Hout) "[Hloans Hw]".
    iPoseProof ("Hdrop" $! v (match out with Returned x => Some x | Raised _ => None end)
      mid (pending out) with "Href Hw") as "H".
    iApply (run_wand drop with "H"). iIntros (u) "H".
    iDestruct "H" as (final Hrelease) "Hw".
    iApply (run_wand with "(Htake Hw)"). iIntros (z) "[Hz Hw]".
    iFrame "Hloans". iExists out, mid, final. iFrame. iPureIntro.
    split; first done. by destruct out.
  Qed.
End Check.
