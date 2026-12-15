From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects DescriptorDefs MemberType Members.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall.

Section Members.
  Context {Σ : gFunctors} {W B O D E Addr Def H : Type}.
  Variable m : member_model W B O D E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable storage : W -> Addr -> B -> member_def -> iProp Σ.
  Variable declared : Def -> member_def -> iProp Σ.
  Variable input : H -> option O -> iProp Σ.

  (* A storage capability includes the right to access the field. It is
     reestablished in the world after any conversion, warning or finalizer. *)
  Definition slot w p b d := (⌜readable m b d w⌝ ∗ storage w p b d)%I.

  Definition get_spec (entry : binding Σ (Addr * Def) (api_result O E)) :=
    (□ ∀ p q b d w, slot w p b d -∗ □ declared q d -∗ runtime w None -∗
      run_effect runtime entry (p,q) (get m b d) w (λ _ after, slot after p b d))%I.

  Definition set_spec (entry : binding Σ (Addr * Def * H) (api_result unit E)) :=
    (□ ∀ p q h b d x w, slot w p b d -∗ □ declared q d -∗ input h x -∗ runtime w None -∗
      run_effect runtime entry (p,q,h) (set m b d x) w
        (λ _ after, slot after p b d ∗ input h x))%I.

  Lemma run_reference entry p q b d w strict x :
    relative d = false -> layout d = Reference strict ->
    view m w b d = Some (ObjectField (Some x)) ->
    get_spec entry -∗ slot w p b d -∗ □ declared q d -∗ runtime w None -∗
    run entry (p,q) (λ out, ⌜out = Returned x⌝ ∗ slot w p b d ∗ runtime w None)%I.
  Proof.
    iIntros (Hrel Hkind Hview) "#Hget Hs #Hd Hw".
    iPoseProof ("Hget" $! p q b d w with "Hs Hd Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hget) "[Hs Hw]".
    apply (read_reference _ _ _ _ _ _ _ _ Hrel Hkind Hview) in Hget as [-> ->]. by iFrame.
  Qed.

  Context {V : Type}.
  Variable denotes : V -> option H -> Prop.
  Variable owns : H -> O -> iProp Σ.

  Definition set_get_post p h b d x w v :=
    (∃ out after, ⌜set_get m b d x w out after⌝ ∗ slot after p b d ∗
      input h x ∗ owned_result runtime denotes owns out after v)%I.

  Lemma run_set_get put read p q h b d x w :
    set_spec put -∗ get_spec (owned_binding denotes owns read) -∗
    slot w p b d -∗ □ declared q d -∗ input h x -∗ runtime w None -∗
    run put (p,q,h) (λ out,
      match out with
      | Returned _ => run read (p,q) (set_get_post p h b d x w)
      | Raised _ => ∀ v, ⌜denotes v None⌝ -∗ set_get_post p h b d x w v
      end)%I.
  Proof.
    iIntros "#Hput #Hread Hs #Hd Hx Hw".
    iPoseProof ("Hput" $! p q h b d x w with "Hs Hd Hx Hw") as "H".
    iApply (run_wand with "H"). iIntros ([[]|e]) "H".
    - iDestruct "H" as (mid Hput) "[[Hs Hx] Hw]".
      iPoseProof ("Hread" $! p q b d mid with "Hs Hd Hw") as "H".
      iApply (run_wand read with "H"). iIntros (v) "H".
      iDestruct "H" as (out) "[Href H]".
      iDestruct "H" as (after Hread) "[Hs Hw]".
      iExists out, after. iFrame "Hs Hx". iSplit.
      + iPureIntro. by exists (Returned tt), mid.
      + destruct out; by iFrame.
    - iDestruct "H" as (mid Hput) "[[Hs Hx] Hw]".
      iIntros (v Hv). iExists (Raised e), mid. iFrame "Hs Hx".
      iSplit; last by iFrame. iPureIntro. by exists (Raised e), mid.
  Qed.
End Members.
