From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls Names DescriptorDefs Descriptors.
From SnakeEyes.Iris Require Import Contract Effects.

Section Descriptors.
  Context {Σ : gFunctors} {W O Fn C E H D : Type}.
  Variable m : descriptor_model W O Fn C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable definition_at : D -> declaration Fn C -> iProp Σ.

  Definition create_spec kind (entry : binding Σ (H * D) (api_result O E)) :=
    (□ ∀ p q cls d w, ⌜descriptor_tag d = kind ∧ is_type (types m) w cls⌝ -∗
      receiver p cls -∗ □ definition_at q d -∗ runtime w None -∗
      run_effect runtime entry (p,q) (create m cls d) w (λ _ _, receiver p cls))%I.

  Lemma run_create kind entry p q cls d w :
    descriptor_tag d = kind -> is_type (types m) w cls ->
    create_spec kind entry -∗ receiver p cls -∗ □ definition_at q d -∗ runtime w None -∗
    run_effect runtime entry (p,q) (create m cls d) w
      (λ out after, receiver p cls ∗
       ⌜match out with
        | Returned x => validate d = None ∧ ∃ name,
            known m after x = Some (Descriptor cls name d) ∧
            utf8_payload (names m) after name (declaration_name d)
        | Raised _ => True
        end⌝)%I.
  Proof.
    iIntros (Hkind Hcls) "#Hapi Hp #Hd Hw".
    iPoseProof ("Hapi" $! p q cls d w with "[//] Hp Hd Hw") as "H".
    iApply (run_effect_wand with "H"). iIntros (out after Hnew) "$".
    iPureIntro. destruct out; last done. by eapply created.
  Qed.

  Definition wrapper_spec (entry : binding Σ (H * H) (api_result O E)) :=
    (□ ∀ p q x self w, ⌜wrapper_input m w x self⌝ -∗
      receiver p x -∗ receiver q self -∗ runtime w None -∗
      run_effect runtime entry (p,q) (new_wrapper m x self) w
        (λ _ _, receiver p x ∗ receiver q self))%I.

  Lemma run_wrapper entry p q x self w :
    wrapper_input m w x self ->
    wrapper_spec entry -∗ receiver p x -∗ receiver q self -∗ runtime w None -∗
    run_effect runtime entry (p,q) (new_wrapper m x self) w
      (λ out after, receiver p x ∗ receiver q self ∗
       ⌜match out with Returned y => wrapped m after y = Some (x,self)
                      | Raised _ => True end⌝)%I.
  Proof.
    iIntros (Hok) "#Hapi Hp Hq Hw".
    iPoseProof ("Hapi" $! p q x self w with "[//] Hp Hq Hw") as "H".
    iApply (run_effect_wand with "H"). by iIntros (out after [_ Hwrap]) "[$ $]".
  Qed.
End Descriptors.
