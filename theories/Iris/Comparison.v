From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls.
From SnakeEyes.Iris Require Import Contract Effects.

Section Comparison.
  Context {Σ : gFunctors} {W O H E Tag : Type}.
  Variable model : comparison_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable denotes : Tag -> comparison -> Prop.
  Local Notation args := (H * H * Tag)%type.
  Local Notation obj_result := (api_result O E).
  Local Notation bool_result := (api_result bool E).

  (* The entry point chooses the tag representation and, for an
     object result, supplies the returned handle's ownership. *)
  Definition comparison_contract {R : Type}
      (action : comparison -> O -> O -> effect W R E)
      (entry : binding Σ args (api_result R E)) : iProp Σ :=
    (□ ∀ p q tag x y op w, ⌜denotes tag op⌝ -∗
       receiver p x -∗ receiver q y -∗ runtime w None -∗
       run_effect runtime entry (p,q,tag) (action op x y) w
         (λ _ _, receiver p x ∗ receiver q y))%I.

  Definition generic_rich_spec := comparison_contract (compare_call model).
  Definition generic_rich_bool_spec := comparison_contract (compare_bool model).

  Definition unicode_action op x y : effect W O E :=
    λ w, succeed (unicode_comparison model op x y w) w.
  Definition generic_unicode_rich_spec := comparison_contract unicode_action.

  Lemma run_comparison {R : Type} (action : comparison -> O -> O -> effect W R E)
      entry p q tag x y op w (Φ : api_result R E -> iProp Σ) :
    denotes tag op ->
    comparison_contract action entry -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    (∀ out after, ⌜action op x y w out after⌝ -∗ receiver p x -∗ receiver q y -∗
      runtime after (pending out) -∗ Φ out) -∗ run entry (p,q,tag) Φ.
  Proof.
    iIntros (Htag) "#Hentry Hp Hq Hw Hk".
    iApply (run_wand with "(Hentry [//] Hp Hq Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hcall) "([Hp Hq] & Hw)". iApply ("Hk" $! out after with "[//] Hp Hq Hw").
  Qed.

  Lemma run_known_comparison {R : Type} (action : comparison -> O -> O -> effect W R E)
      entry p q tag x y op w result final :
    denotes tag op ->
    (forall out after, action op x y w out after -> out = result /\ after = final) ->
    comparison_contract action entry -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    run entry (p,q,tag) (λ out,
      ⌜out = result⌝ ∗ receiver p x ∗ receiver q y ∗ runtime final (pending result))%I.
  Proof.
    iIntros (Htag Hknown) "Hentry Hp Hq Hw".
    iApply (run_comparison _ _ _ _ _ _ _ _ _ _ Htag with "Hentry Hp Hq Hw").
    iIntros (out after Hout) "Hp Hq Hw". destruct (Hknown _ _ Hout) as [-> ->]. by iFrame.
  Qed.

  (* Only the Boolean entry short-circuits identity. Rich comparison
     itself may still invoke the method even with identical operands. *)
  Lemma run_identity_comparison (entry : binding Σ args bool_result) p q tag x y op w b :
    denotes tag op -> identical model x y = true -> identity_result model op x y = Some b ->
    generic_rich_bool_spec entry -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    run entry (p,q,tag) (λ out,
      ⌜out = Returned b⌝ ∗ receiver p x ∗ receiver q y ∗ runtime w None)%I.
  Proof.
    iIntros (Htag Hsame Hidentity) "Hentry Hp Hq Hw".
    iApply (run_known_comparison _ _ _ _ _ _ _ _ _ (Returned b) w Htag
      with "Hentry Hp Hq Hw").
    intros out after. by rewrite /compare_bool Hsame Hidentity.
  Qed.

  Lemma run_unicode_rich (entry : binding Σ args obj_result) p q tag x y op w :
    denotes tag op ->
    generic_unicode_rich_spec entry -∗ receiver p x -∗ receiver q y -∗ runtime w None -∗
    run entry (p,q,tag) (λ out, ⌜out = Returned (unicode_comparison model op x y w)⌝ ∗
      receiver p x ∗ receiver q y ∗ runtime w None)%I.
  Proof.
    iIntros (Htag) "Hentry Hp Hq Hw".
    iApply (run_known_comparison _ _ _ _ _ _ _ _ _
      (Returned (unicode_comparison model op x y w)) w Htag with "Hentry Hp Hq Hw").
    done.
  Qed.
End Comparison.
