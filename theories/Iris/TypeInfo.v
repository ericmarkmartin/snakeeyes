From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Modules TypeInfo.
From SnakeEyes.Iris Require Import Contract Observation.

Section Types.
  Context {Σ : gFunctors} {W O P E H V I : Type}.
  Variable model : type_model W O P E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable borrow : W -> api_result O E -> V -> Prop.
  Variable pointer : W -> api_result (option P) E -> V -> Prop.
  Variable definition_ref : P -> iProp Σ.
  Variable index : I -> Z -> Prop.

  Definition slot_spec last (entry : binding Σ (H * I) V) :=
    observation_spec runtime (λ h a, receiver h.1 a.1 ∗ ⌜index h.2 a.2⌝)%I
      (λ w a, usable model w a.1) (λ a, type_slot model last a.1 a.2) pointer entry.

  Definition module_spec (entry : binding Σ H V) :=
    observation_spec runtime receiver (usable model) (type_module model Direct) borrow entry.

  Definition by_def_spec (entry : binding Σ (H * P) V) :=
    observation_spec runtime
      (λ h a, receiver h.1 a.1 ∗ ⌜h.2 = a.2⌝ ∗ definition_ref a.2)%I
      (λ w a, usable model w a.1)
      (λ a, type_module model (ByDefinition a.2) a.1) borrow entry.

  Definition state_spec (entry : binding Σ H V) :=
    observation_spec runtime receiver (usable model) (type_state model) pointer entry.

  Lemma direct_module entry p cls w m :
    usable model w cls -> origin model w cls = Some m ->
    module_spec entry -∗ receiver p cls -∗ runtime w None -∗
    run entry p (λ v, receiver p cls ∗ ⌜borrow w (Returned m) v⌝ ∗ runtime w None)%I.
  Proof.
    iIntros (Hcls Hm) "Hapi Hp Hw".
    iApply (observed_known _ _ _ _ _ _ _ _ _ (Returned m) w Hcls with "Hapi Hp Hw").
    intros out after. exact (module_found model Direct cls w m out after Hm).
  Qed.

  Lemma absent_state entry p cls w m d :
    usable model w cls -> origin model w cls = Some m ->
    modules (registry model) w m = Some d -> state d = None ->
    state_spec entry -∗ receiver p cls -∗ runtime w None -∗
    run entry p (λ v, receiver p cls ∗ ⌜pointer w (Returned None) v⌝ ∗ runtime w None)%I.
  Proof.
    iIntros (Hcls Hm Hd Hnull) "Hapi Hp Hw".
    iApply (observed_known _ _ _ _ _ _ _ _ _ (Returned None) w Hcls with "Hapi Hp Hw").
    intros out after. exact (stateless model cls m w d out after Hm Hd Hnull).
  Qed.

  Variable alignment : Z.
  Variable at_offset : H -> Z -> V -> Prop.

  Definition data_spec (entry : binding Σ (H * H) V) : iProp Σ :=
    (□ ∀ p q x cls ext w err, ⌜extended_instance model w x cls ext⌝ -∗
      receiver p x -∗ receiver q cls -∗ runtime w err -∗ run entry (p,q) (λ v,
        ⌜at_offset p (data_offset alignment ext) v⌝ ∗
        receiver p x ∗ receiver q cls ∗ runtime w err))%I.

  Definition size_spec (entry : binding Σ H Z) : iProp Σ :=
    (□ ∀ p cls ext w err, ⌜usable model w cls ∧ reserved model w cls = Some ext⌝ -∗
      receiver p cls -∗ runtime w err -∗ run entry p (λ n,
        ⌜n = data_size alignment ext⌝ ∗ receiver p cls ∗ runtime w err))%I.

  Definition modify_spec (entry : binding Σ H unit) : iProp Σ :=
    (□ ∀ p cls w, ⌜usable model w cls ∧ mutable_type model w cls⌝ -∗ receiver p cls -∗
       runtime w None -∗ run entry p (λ _, receiver p cls ∗
         ∃ after, ⌜modified model cls w after⌝ ∗ runtime after None))%I.

  Definition clear_spec modulus (entry : binding Σ unit Z) : iProp Σ :=
    (□ ∀ w err, runtime w err -∗ run entry tt (λ n,
      ∃ after, ⌜clear_cache model modulus w n after⌝ ∗ runtime after err))%I.
End Types.
