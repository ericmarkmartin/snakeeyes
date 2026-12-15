From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls CallFrame CallDispatch.
From SnakeEyes.Iris Require Import Contract Argument Effects ObjectCall Methods OperatorPhase
  Calls Loan Publication CallFrame CallDispatch.

(* The public entries have different nullability rules. Each supplies
   the same packed call, protects its own loans until return and
   publishes only the separate reference produced by that call. *)
Section Export.
  Context {Σ : gFunctors} {W O E H V P : Type}.
  Variable model : call_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable argument : H -> option O -> iProp Σ.
  Variable denotes : V -> option P -> Prop.
  Variable owns : P -> O -> iProp Σ.
  Variable resolve : binding Σ H O.
  Variable optional : binding Σ H (option O).
  Local Notation result := (api_result O E).
  Variable call : binding Σ (O * packed_args O) result.
  Variable publish : binding Σ result V.
  Local Notation read := (loan_spec runtime receiver hold resolve).
  Local Notation opt := (loan_spec runtime argument (accepted_ref hold) optional).
  Local Notation packed := (packed_call_spec model runtime hold call).
  Local Notation output := (publication_spec runtime hold denotes owns publish).
  Local Notation entry := (publish_binding call publish).
  Local Notation public := (owned_binding denotes owns).

  Lemma export_noargs :
    read -∗ packed -∗ output -∗
    generic_noargs_spec model runtime receiver
      (public (loan_binding resolve (reindex_binding entry (λ f, (f,(None,None)))))).
  Proof.
    iIntros "#Hread #Hcall #Hpublish !>" (p f w) "Hp Hw".
    iApply (run_wand resolve with "(Hread Hp Hw)"). iIntros (obj) "(-> & Hf & Hclose & Hw)".
    iApply (publish_run runtime hold denotes owns call publish (f,(None,None))
      (packed_call model f (None,None)) w (λ _ _, receiver p f) with "Hpublish").
    iPoseProof ("Hcall" $! f (None,None) w with "[//] Hf [] Hw") as "H"; first done.
    iApply (run_effect_wand with "H"). iIntros (out after _) "(Hf & _ & $)". by iApply "Hclose".
  Qed.

  Lemma publish_arguments f a w (loans : iProp Σ) :
    packed_valid model w a -> packed -∗ output -∗
    hold f -∗ packed_refs hold a -∗ (hold f -∗ packed_refs hold a -∗ loans) -∗ runtime w None -∗
    run (public entry) (f,a) (λ out, loans ∗ callback_post model runtime f a.1 a.2 w out)%I.
  Proof.
    iIntros (Hvalid) "#Hcall #Hpublish Hf Ha Hclose Hw".
    iApply (run_wand call with "(Hcall [//] Hf Ha Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[(Hf & Ha & Hv) Hw]".
    iApply (run_wand publish with "(Hpublish Hv Hw)"). iIntros (v) "[Hv Hw]".
    iExists out. iFrame "Hv". iSplitL "Hclose Hf Ha"; first by iApply ("Hclose" with "Hf Ha").
    iExists after. by iFrame.
  Qed.

  Lemma export_args :
    read -∗ opt -∗ packed -∗ output -∗
    generic_args_spec model runtime receiver argument
      (public (loan_binding (pair_binding resolve optional)
        (reindex_binding entry (λ a, (a.1,(a.2,None)))))).
  Proof.
    iIntros "#Hread #Hopt #Hcall #Hpublish !>" (p q f args w Hv) "Hp Hq Hw".
    iApply (run_wand resolve with "(Hread Hp Hw)"). iIntros (x) "(-> & Hf & Hp & Hw)".
    iApply (run_wand optional with "(Hopt Hq Hw)"). iIntros (a) "(-> & Ha & Hq & Hw)".
    iPoseProof (publish_arguments f (args,None) w (receiver p f ∗ argument q args)%I
      with "Hcall Hpublish Hf [Ha] [Hp Hq] Hw") as "H".
    - by split.
    - by iFrame.
    - iIntros "Hf [Ha _]". iSplitL "Hp Hf"; [by iApply "Hp"|by iApply "Hq"].
    - iApply (run_wand with "H"). iIntros (out) "[[$ $] $]".
  Qed.

  Lemma export_kwargs :
    read -∗ opt -∗ packed -∗ output -∗
    generic_kwargs_spec model runtime receiver argument
      (public (loan_binding (pair_binding (pair_binding resolve resolve) optional)
        (reindex_binding entry (λ a, (a.1.1,(Some a.1.2,a.2)))))).
  Proof.
    iIntros "#Hread #Hopt #Hcall #Hpublish !>" (p q r f args kw w Hargs Hkw) "Hp Hq Hr Hw".
    iApply (run_wand resolve with "(Hread Hp Hw)"). iIntros (x) "(-> & Hf & Hp & Hw)".
    iApply (run_wand resolve with "(Hread Hq Hw)"). iIntros (y) "(-> & Ha & Hq & Hw)".
    iApply (run_wand optional with "(Hopt Hr Hw)"). iIntros (z) "(-> & Hkw & Hr & Hw)".
    iPoseProof (publish_arguments f (Some args,kw) w
      (receiver p f ∗ receiver q args ∗ argument r kw)%I
      with "Hcall Hpublish Hf [Ha Hkw] [Hp Hq Hr] Hw") as "H".
    - by split.
    - by iFrame.
    - iIntros "Hf [Ha Hkw]". iSplitL "Hp Hf"; first by iApply "Hp".
      iSplitL "Hq Ha"; [by iApply "Hq"|by iApply "Hr"].
    - iApply (run_wand with "H"). iIntros (out) "[($ & $ & $) $]".
  Qed.
End Export.
