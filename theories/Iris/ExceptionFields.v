From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Errors ExceptionFields.
From SnakeEyes.Iris Require Import Contract Effects.

Section Fields.
  Context {Σ : gFunctors} {W O E H V B : Type}.
  Variable m : field_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable reference : option O -> V -> iProp Σ.
  Variable loan : iProp Σ -> text -> B -> iProp Σ.
  Let instance w x e := instance_of (view m) w x = Some e.

  Definition name_spec (entry : binding Σ H B) : iProp Σ :=
    (□ ∀ p cls w err, ⌜class_valid (view m) w cls⌝ -∗
       receiver p cls -∗ runtime w err -∗ run entry p (λ v,
         receiver p cls ∗ loan (runtime w err) (type_name m w cls) v))%I.

  Definition getter_spec f (entry : binding Σ H V) : iProp Σ :=
    (□ ∀ p x e w err, ⌜instance w x e⌝ -∗ receiver p x -∗ runtime w err -∗
       run entry p (λ v, receiver p x ∗ reference (stored m f w e) v ∗ runtime w err))%I.

  (* Args borrows its input. The cause and context setters take the
     optional ownership obligation outright, including on self-assignment. *)
  Definition set_args_spec (entry : binding Σ (H * H) unit) : iProp Σ :=
    (□ ∀ p q x e value w err, ⌜instance w x e⌝ -∗
      receiver p x -∗ live q (Some value) -∗ runtime w err -∗
      run entry (p,q) (λ _, receiver p x ∗ live q (Some value) ∗
        ∃ after, ⌜replace m Args e (Some value) w err after⌝ ∗ runtime after err))%I.

  Definition link_result which p x e value w err : iProp Σ :=
    (receiver p x ∗ ∃ after, ⌜replace m (Link which) e value w err after⌝ ∗
      runtime after err)%I.

  Definition set_link_spec which (entry : binding Σ (H * V) unit) : iProp Σ :=
    (□ ∀ p v x e value w err, ⌜instance w x e⌝ -∗
      receiver p x -∗ reference value v -∗ runtime w err -∗
      run entry (p,v) (λ _, link_result which p x e value w err))%I.

  Definition set_trace_spec (entry : binding Σ (H * H) (api_result unit E)) : iProp Σ :=
    (□ ∀ p q x e value w, ⌜instance w x e⌝ -∗
      receiver p x -∗ live q value -∗ runtime w None -∗
      run_effect runtime entry (p,q) (λ before, set_trace m e before value) w
        (λ _ _, receiver p x ∗ live q value))%I.

  Lemma run_transfer from to get put p x e w err :
    instance w x e ->
    getter_spec (Link from) get -∗ set_link_spec to put -∗
    receiver p x -∗ runtime w err -∗
    run get p (λ v, run put (p,v) (λ _, link_result to p x e (linked m from w e) w err)).
  Proof.
    iIntros (Hx) "#Hget #Hput Hp Hw".
    iPoseProof ("Hget" $! p x e w err with "[//] Hp Hw") as "H".
    iApply (run_wand with "H"). iIntros (v) "(Hp & Hv & Hw)".
    by iApply ("Hput" $! p v x e (linked m from w e) w err with "[//] Hp Hv Hw").
  Qed.

  Lemma run_clear_trace put p q x e w :
    instance w x e ->
    set_trace_spec put -∗ receiver p x -∗ live q (Some (none_object (view m))) -∗
    runtime w None -∗ run put (p,q) (λ out,
      ⌜out = Returned tt⌝ ∗ receiver p x ∗ live q (Some (none_object (view m))) ∗
      ∃ after, ⌜replace m Trace e None w None after⌝ ∗ runtime after None)%I.
  Proof.
    iIntros (Hx) "#Hput Hp Hq Hw".
    iPoseProof ("Hput" $! p q x e (Some (none_object (view m))) w
      with "[//] Hp Hq Hw") as "H".
    iApply (run_wand with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "[[$ $] Hw]".
    destruct (clear_trace _ _ _ _ _ Hout) as [-> Hreplace].
    iSplit; first done. iExists after. by iFrame.
  Qed.
End Fields.
