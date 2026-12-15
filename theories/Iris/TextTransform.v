From Stdlib Require Import List ZArith.
From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Indexed Text TextTransform.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall Temporary.

Require SnakeEyes.Iris.Text.
Local Open Scope Z_scope.

Section Transform.
  Context {Σ : gFunctors} {W O E H I F P : Type}.
  Variable m : transform_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable index : I -> Z -> Prop.
  Variable integer : F -> Z -> Prop.
  Variable policy : P -> option text -> iProp Σ.
  Let tm := text_ops m.
  Local Notation result := (api_result O E).

  Definition argument := Iris.Text.argument tm receiver.

  Definition split_spec dir (entry : binding Σ (H * H * I) result) : iProp Σ :=
    (□ ∀ p q i x y s sep limit w, ⌜index i limit⌝ -∗
      ⌜optional_text m w y sep⌝ -∗ argument p w x s -∗ live q y -∗ runtime w None -∗
      run_effect runtime entry (p,q,i) (split_call m dir y sep limit s) w
        (λ _ _, receiver p x ∗ live q y))%I.

  Definition partition_spec dir (entry : binding Σ (H * H) result) : iProp Σ :=
    (□ ∀ p q x y s sep w, argument p w x s -∗ argument q w y sep -∗ runtime w None -∗
      run_effect runtime entry (p,q) (partition_call m dir sep s) w
        (λ _ _, receiver p x ∗ receiver q y))%I.

  Definition splitlines_spec (entry : binding Σ (H * F) result) : iProp Σ :=
    (□ ∀ p i x s flag w, ⌜integer i flag⌝ -∗ argument p w x s -∗ runtime w None -∗
      run_effect runtime entry (p,i) (splitlines_call m flag s) w (λ _ _, receiver p x))%I.

  Definition replace_spec (entry : binding Σ (H * H * H * I) result) : iProp Σ :=
    (□ ∀ p q r i x y z s old new limit w, ⌜index i limit⌝ -∗
      argument p w x s -∗ argument q w y old -∗ argument r w z new -∗ runtime w None -∗
      run_effect runtime entry (p,q,r,i) (replace_call m x old new limit s) w
        (λ _ _, receiver p x ∗ receiver q y ∗ receiver r z))%I.

  Definition join_spec (entry : binding Σ (H * H) result) : iProp Σ :=
    (□ ∀ p q x y sep w, ⌜optional_text m w x sep⌝ -∗ live p x -∗
      receiver q y -∗ runtime w None -∗
      run_effect runtime entry (p,q) (join_call m sep y) w
        (λ _ _, live p x ∗ receiver q y))%I.

  Definition percent_spec (entry : binding Σ (H * H) result) : iProp Σ :=
    (□ ∀ p q x args s w, argument p w x s -∗ receiver q args -∗ runtime w None -∗
      run_effect runtime entry (p,q) (percent_format m x args s) w
        (λ _ _, receiver p x ∗ receiver q args))%I.

  Definition translate_spec (entry : binding Σ (H * H * P) result) : iProp Σ :=
    (□ ∀ p q r x table s errors w, argument p w x s -∗ receiver q table -∗
      policy r errors -∗ runtime w None -∗
      run_effect runtime entry (p,q,r) (translate_call m x table errors s) w
        (λ _ _, receiver p x ∗ receiver q table ∗ policy r errors))%I.

  Lemma run_percent_string entry p q fmt arg s w :
    string_view tm w arg s -> exact_string tm w arg = true ->
    contents (arrays m) TuplePayload w arg = None ->
    percent_spec entry -∗ argument p w fmt [37;115] -∗ receiver q arg -∗ runtime w None -∗
    run_effect runtime entry (p,q) (λ _, yields_text m s) w
      (λ _ _, receiver p fmt ∗ receiver q arg)%I.
  Proof.
    iIntros (Hs Hx Htuple) "#Hapi Hp Hq Hw".
    iApply (run_wand with "(Hapi Hp Hq Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hout) "H". iExists after. iFrame.
    iPureIntro. eapply percent_string; eassumption.
  Qed.

  Context {V : Type}.
  Variable owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable test : H -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.

  Definition rejoin_post dir p q x y sep limit s w v :=
    (receiver p x ∗ live q (Some y) ∗
      owned_post runtime denotes owns (rejoin_action m release dir y sep limit s w) v)%I.

  (* Recover the separator view after splitting, borrow the temporary
     list for joining, then release it on both exits of the second call. *)
  Lemma run_rejoin dir split join drop p q i x y s sep limit w :
    index i limit -> string_view tm w y sep ->
    split_spec dir (owned_binding denotes owns split) -∗
    join_spec (owned_binding denotes owns join) -∗
    release_spec runtime denotes owns release drop -∗ object_loan receiver owns test -∗
    argument p w x s -∗ live q (Some y) -∗ runtime w None -∗
    run split (p,q,i) (λ v,
      (⌜denotes v None⌝ ∗ ∀ z, ⌜denotes z None⌝ -∗ rejoin_post dir p q x y sep limit s w z) ∨
      (∃ h, ⌜denotes v (Some h)⌝ ∗ test h ∗ run join (q,h) (λ r,
        ⌜∃ value, denotes r value⌝ ∗ run drop v (λ _, rejoin_post dir p q x y sep limit s w r))))%I.
  Proof.
    iIntros (Hi Hsep) "#Hsplit #Hjoin Hdrop Hloan Hp Hq Hw".
    iPoseProof ("Hsplit" $! p q i x (Some y) s (Some sep) limit w
      with "[//] [//] Hp Hq Hw") as "H".
    iApply (run_temporary runtime receiver owns denotes test release split join drop
      (λ h, (q,h)) (p,q,i) w (receiver p x ∗ live q (Some y))%I
      (split_call m dir (Some y) (Some sep) limit s) (join_call m (Some sep))
      (rejoin_post dir p q x y sep limit s w) with "H Hdrop Hloan [] []").
    - iIntros (h parts mid Hfirst) "Hparts [Hp Hq] Hw".
      iPoseProof ("Hjoin" $! q h (Some y) parts (Some sep) mid
        with "[] Hq Hparts Hw") as "H"; first by iPureIntro; exact (proj1 Hfirst).
      iApply (run_effect_wand with "H").
      iIntros (out after _) "[Hq Hparts]". by iFrame.
    - iIntros (r) "[Hp Hq] Hout". rewrite /rejoin_post /rejoin_action. by iFrame.
  Qed.
End Transform.
