From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result ModuleDef ExtensionDef ModuleCreation.
From SnakeEyes.Iris Require Import Contract Effects.

Section Creation.
  Context {Σ : gFunctors} {W O D Fn E H V : Type}.
  Variable m : creation W O D Fn E.
  Variable limit : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable header : W -> D -> iProp Σ.
  Variable declaration : D -> description Fn -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable integer : V -> Z -> Prop.
  Let extm := ext m.
  Let declared d := declaration d (body extm d).

  (* Initialization may number a definition even if creation later
     fails. Keep the returned header tied to the final world. *)
  Definition single_spec (entry : binding Σ (D * V) (api_result O E)) : iProp Σ :=
    (□ ∀ d ver v w, ⌜integer ver v ∧ can_init (numbers extm) limit d w⌝ -∗
      header w d -∗ declared d -∗ runtime w None -∗
      run_effect runtime entry (d,ver) (single m limit d v) w
        (λ _ after, header after d ∗ declared d))%I.

  Definition multi_spec (entry : binding Σ (D * H * V) (api_result O E)) : iProp Σ :=
    (□ ∀ d h ver spec v w, ⌜integer ver v ∧ can_init (numbers extm) limit d w⌝ -∗
      header w d -∗ declared d -∗ receiver h spec -∗ runtime w None -∗
      run_effect runtime entry (d,h,ver) (multi m limit d spec v) w
        (λ _ after, header after d ∗ declared d ∗ receiver h spec))%I.

  Definition single_abi (entry : binding Σ D (api_result O E)) : iProp Σ :=
    (□ ∀ d w, ⌜can_init (numbers extm) limit d w⌝ -∗
      header w d -∗ declared d -∗ runtime w None -∗
      run_effect runtime entry d (single m limit d abi_version) w
        (λ _ after, header after d ∗ declared d))%I.

  Definition multi_abi (entry : binding Σ (D * H) (api_result O E)) : iProp Σ :=
    (□ ∀ d h spec w, ⌜can_init (numbers extm) limit d w⌝ -∗
      header w d -∗ declared d -∗ receiver h spec -∗ runtime w None -∗
      run_effect runtime entry (d,h) (multi m limit d spec abi_version) w
        (λ _ after, header after d ∗ declared d ∗ receiver h spec))%I.

  Lemma run_single_abi entry d ver w :
    integer ver abi_version -> can_init (numbers extm) limit d w ->
    single_spec entry -∗ header w d -∗ declared d -∗ runtime w None -∗
    run_effect runtime entry (d,ver) (single m limit d abi_version) w
      (λ _ after, header after d ∗ declared d)%I.
  Proof.
    iIntros (Hv Hinit) "#Hapi Hbase Hdecl Hw".
    iApply ("Hapi" $! d ver abi_version w with "[] Hbase Hdecl Hw"). done.
  Qed.

  Lemma run_multi_abi entry d h ver spec w :
    integer ver abi_version -> can_init (numbers extm) limit d w ->
    multi_spec entry -∗ header w d -∗ declared d -∗ receiver h spec -∗ runtime w None -∗
    run_effect runtime entry (d,h,ver) (multi m limit d spec abi_version) w
      (λ _ after, header after d ∗ declared d ∗ receiver h spec)%I.
  Proof.
    iIntros (Hv Hinit) "#Hapi Hbase Hdecl Hspec Hw".
    iApply ("Hapi" $! d h ver spec abi_version w with "[] Hbase Hdecl Hspec Hw"). done.
  Qed.
End Creation.
