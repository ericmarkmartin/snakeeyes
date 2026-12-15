From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects ModuleDef StateModules.
From SnakeEyes.Iris Require Import Contract Effects Reference OptionalObject.

Section Table.
  Context {Σ : gFunctors} {W O D E H V : Type}.
  Variable m : registry W O D E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable fields : W -> D -> iProp Σ.
  Variable receiver owned : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.

  Definition find_spec (entry : binding Σ D V) : iProp Σ :=
    (□ ∀ d w saved, fields w d -∗ runtime w saved -∗
      run entry d (λ v, fields w d ∗
        ⌜current_borrow denotes live address w (find m d w) v⌝ ∗ runtime w saved))%I.

  Definition add_spec (entry : binding Σ (H * D) (api_result unit E)) : iProp Σ :=
    (□ ∀ p d x w, ⌜admissible m d x w⌝ -∗
      receiver p x -∗ fields w d -∗ runtime w None -∗
      run_effect runtime entry (p,d) (add m d x) w
        (λ _ after, receiver p x ∗ fields after d))%I.

  Definition remove_spec (entry : binding Σ D (api_result unit E)) : iProp Σ :=
    (□ ∀ d w, ⌜remove_hazard m d w = None⌝ -∗ fields w d -∗ runtime w None -∗
      run_effect runtime entry d (remove m d) w (λ _ after, fields after d))%I.

  Definition retained d w saved v : iProp Σ :=
    (fields w d ∗ optional_owned denotes owned (find m d w) v ∗ runtime w saved)%I.

  Lemma run_retain entry promote d w saved :
    find_spec entry -∗ promote_spec runtime denotes owned live address promote -∗
    fields w d -∗ runtime w saved -∗
    run entry d (λ v, run promote v (retained d w saved)).
  Proof.
    iIntros "#Hfind #Hpromote Hd Hw".
    iApply (run_wand with "(Hfind Hd Hw)"). iIntros (v) "(Hd & %Hv & Hw)".
    iPoseProof ("Hpromote" $! v (find m d w) w saved with "[//] Hw") as "H".
    iApply (run_wand with "H"). by iIntros (r) "[$ $]".
  Qed.

  (* A fresh insertion displaces only the immortal None sentinel.
     Replacement of a real module requires the more general add_spec. *)
  Lemma run_vacant entry p d x w :
    admissible m d x w -> find m d w = None ->
    add_spec entry -∗ receiver p x -∗ fields w d -∗ runtime w None -∗
    run_effect runtime entry (p,d) (add m d x) w (λ out after,
      receiver p x ∗ fields after d ∗
      ⌜out = Returned tt -> find m d after = Some x⌝)%I.
  Proof.
    iIntros (Hsafe Hvacant) "#Hapi Hp Hd Hw".
    iPoseProof ("Hapi" $! p d x w with "[//] Hp Hd Hw") as "H".
    iApply (run_effect_wand with "H"). iIntros (out after Hstep) "[$ $]".
    iPureIntro. intros ->. exact (vacant_add _ _ _ _ _ Hsafe Hvacant Hstep).
  Qed.
End Table.
