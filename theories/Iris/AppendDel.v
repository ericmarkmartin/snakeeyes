From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import StringMutation.
From SnakeEyes.Iris Require Import Contract Reference StringMutation.

Section AppendDel.
  Context {Σ : gFunctors} {W O E H V S : Type}.
  Variable model : mutation_model W O E.
  Variable bound : Z.
  Variable runtime : W -> option E -> iProp Σ.
  Variable slot : S -> option O -> iProp Σ.
  Variable live : H -> option O -> iProp Σ.
  Variable owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable emit : H -> V.
  Local Notation right := (λ h y, optional_owned denotes owns y (emit h)).

  (* Release the second operand after every return from the first
     binding, including a skipped append or a pending exception. *)
  Definition append_del (first : binding Σ (S * H) unit) (dec : binding Σ V unit)
      : binding Σ (S * H) unit.
  Proof.
    refine {| run := λ pair Φ, run first pair (λ _, run dec (emit pair.2) Φ) |}.
    iIntros (pair Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (u) "H". by iApply (run_wand with "H Hk").
  Defined.

  Definition append_loan : iProp Σ :=
    (□ ∀ h y, right h y -∗ live h y ∗ (live h y -∗ right h y))%I.

  (* A released object may execute arbitrary cleanup. Only the data
     protected by the remaining strong slot has to survive. *)
  Definition append_stability kind : iProp Σ :=
    (□ ∀ p x y err mid after, ⌜release model y err mid after⌝ -∗
      slot p (Some x) -∗ runtime after err -∗
      ⌜stable_result model kind (Some x) mid after⌝)%I.

  Lemma append_stable_identity kind :
    (∀ y err mid after, release model y err mid after -> after = mid) ->
    ⊢ append_stability kind.
  Proof.
    intros Hsame. iIntros "!>" (p x y err mid after Hrelease) "_ _".
    iPureIntro. rewrite (Hsame _ _ _ _ Hrelease). destruct kind; simpl; auto.
  Qed.

  Lemma append_stable_after kind p x y err mid after :
    release_effect (release model) y err mid after ->
    append_stability kind -∗ slot p x -∗ runtime after err -∗
    ⌜stable_result model kind x mid after⌝.
  Proof.
    iIntros (Hrelease) "#Hstable Hp Hw". destruct x as [x|]; last done.
    destruct y as [y|].
    - by iApply ("Hstable" $! p x y err mid after with "[] Hp Hw").
    - change (after = mid) in Hrelease. subst after. iPureIntro. destruct kind; simpl; auto.
  Qed.

  Lemma run_append_del kind first dec :
    append_spec model bound runtime slot live right kind Keep first -∗
    release_spec runtime denotes owns (release model) dec -∗
    append_loan -∗ append_stability kind -∗
    append_spec model bound runtime slot live right kind Consume (append_del first dec).
  Proof.
    iIntros "#Hfirst #Hdec #Hloan #Hstable !>" (p q x y w err Hpre) "Hp Hq Hw".
    iDestruct ("Hloan" with "Hq") as "[Hq Hback]".
    iPoseProof ("Hfirst" $! p q x y w err with "[] Hp Hq Hw") as "Hcall"; first done.
    iApply (run_wand with "Hcall"). iIntros (_) "[Hq H]".
    iDestruct "H" as (result next mid Happend) "[Hp Hmid]".
    destruct Happend as (before & Hcore & Hmid). change (mid = before) in Hmid. subst before.
    iDestruct ("Hback" with "Hq") as "Hq".
    iPoseProof ("Hdec" $! (emit q) y mid next with "Hq Hmid") as "Hcall".
    iApply (run_wand with "Hcall"). iIntros (_) "(%after & %Hrelease & Hafter)".
    iDestruct (append_stable_after _ _ _ _ _ _ _ Hrelease with "Hstable Hp Hafter") as %Hkeep.
    iSplit; first done. iExists result, next, after. iFrame.
    iPureIntro. exists mid. split; first done. split; last done. by destruct y.
  Qed.
End AppendDel.
