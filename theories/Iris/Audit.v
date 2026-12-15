From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Text Audit.
From SnakeEyes.Iris Require Import Contract.

Section Audit.
  Context {Σ : gFunctors} {W O C E H S : Type}.
  Variable m : audit_model W O C E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable bytes : S -> text -> iProp Σ.
  Variable optional : H -> option O -> iProp Σ.
  Local Notation result := (api_result unit E).

  Definition event_post p event args w saved (out : result) : iProp Σ :=
    (bytes p event ∗ ∃ after, ⌜tuple m event args saved w out after⌝ ∗
       runtime after (indicator saved out))%I.

  Definition tuple_spec (entry : binding Σ (S * H) result) : iProp Σ :=
    (□ ∀ p h event args w saved, ⌜admissible m w args⌝ -∗
      bytes p event -∗ optional h args -∗ runtime w saved -∗
      run entry (p,h) (λ out, optional h args ∗ event_post p event args w saved out))%I.

  Definition empty_spec (entry : binding Σ S result) : iProp Σ :=
    (□ ∀ p event w saved, bytes p event -∗ runtime w saved -∗
      run entry p (event_post p event None w saved))%I.

  Lemma run_tuple_empty entry p null event w saved :
    tuple_spec entry -∗ bytes p event -∗ optional null None -∗ runtime w saved -∗
    run entry (p,null) (event_post p event None w saved).
  Proof.
    iIntros "#Hapi Hp Hnull Hw".
    iPoseProof ("Hapi" $! p null event None w saved with "[] Hp Hnull Hw") as "H"; first done.
    iApply (run_wand with "H"). by iIntros (out) "[_ $]".
  Qed.

  Lemma run_idle entry p event w saved :
    enabled m w = false ->
    empty_spec entry -∗ bytes p event -∗ runtime w saved -∗
    run entry p (λ out, ⌜out = Returned tt⌝ ∗ bytes p event ∗ runtime w saved)%I.
  Proof.
    iIntros (Hoff) "#Hapi Hp Hw". iApply (run_wand with "(Hapi Hp Hw)").
    iIntros (out) "[$ H]". iDestruct "H" as (after Hstep) "Hw".
    rewrite empty_tuple_equiv in Hstep.
    destruct (idle _ _ _ _ _ _ _ Hoff Hstep) as [-> [-> _]]. by iFrame.
  Qed.

  Variable pack : list O -> effect W O E.
  Variable null_item : W -> E -> W -> Prop.

  Definition format_O : text := [79%Z].

  Definition single_spec (entry : binding Σ (S * S * H) result) : iProp Σ :=
    (□ ∀ p q h event item w saved, ⌜admissible m w item⌝ -∗
      bytes p event -∗ bytes q format_O -∗ optional h item -∗ runtime w saved -∗
      run entry (p,q,h) (λ out, bytes p event ∗ bytes q format_O ∗ optional h item ∗
        ∃ after, ⌜single m pack null_item event item saved w out after⌝ ∗
          runtime after (indicator saved out)))%I.

  Lemma run_single_tuple entry p q h event obj xs w saved :
    attached m w = true -> contents (tuple_ops m) TuplePayload w obj = Some xs ->
    single_spec entry -∗ bytes p event -∗ bytes q format_O -∗ optional h (Some obj) -∗
    runtime w saved -∗
    run entry (p,q,h) (λ out, bytes q format_O ∗ optional h (Some obj) ∗
      event_post p event (Some obj) w saved out)%I.
  Proof.
    iIntros (Hready Htuple) "#Hapi Hp Hq Hh Hw".
    iPoseProof ("Hapi" $! p q h event (Some obj) w saved
      with "[] Hp Hq Hh Hw") as "H"; first done.
    iApply (run_wand with "H"). iIntros (out) "(Hp & $ & $ & H)".
    iDestruct "H" as (after Hstep) "Hw". iFrame "Hp". iExists after. iFrame.
    iPureIntro. by apply (tuple_format_equiv m pack null_item event obj xs saved w out after Htuple).
  Qed.
End Audit.
