From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Lookup.
From SnakeEyes.Iris Require Import Contract Effects ObjectCall Publication OptionalPublication
  StatusOutput Loan Lookup FilteredLookup.

Section Export.
  Context {Σ : gFunctors} {W O E H V P : Type}.
  Variable model : lookup_model W O E.
  Variable kind : lookup_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> O -> iProp Σ.
  Variable unicode : W -> O -> Prop.
  Variable borrow : O * O -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Variable denotes : V -> option P -> Prop.
  Variable owns : P -> O -> iProp Σ.

  Lemma export_get resolve read publish :
    loan_spec runtime (pair_resources receiver receiver) borrow resolve -∗
    strong_get_spec model kind runtime unicode borrow hold read -∗
    publication_spec runtime hold denotes owns publish -∗
    get_spec model runtime receiver unicode kind
      (owned_binding denotes owns (loan_binding resolve (publish_binding read publish))).
  Proof.
    iIntros "#Hloan #Hread #Hpub !>" (p q x k w Hvalid) "Hp Hq Hw".
    iPoseProof ("Hloan" $! (p,q) (x,k) w with "[Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand resolve with "H"). iIntros (args) "(-> & Ha & Hclose & Hw)".
    iApply (publish_run runtime hold denotes owns read publish (x,k) (get model kind x k)
      w (λ _ _, receiver p x ∗ receiver q k)%I with "Hpub").
    iApply (run_effect_wand with "(Hread [//] Ha Hw)"). iIntros (out after _) "[Ha Hv]".
    iFrame "Hv". by iApply "Hclose".
  Qed.

  Lemma export_optional resolve read publish :
    loan_spec runtime (pair_resources receiver receiver) borrow resolve -∗
    strong_lookup_spec model kind runtime unicode borrow hold read -∗
    optional_publication_spec runtime hold denotes owns publish -∗
    optional_spec model runtime receiver unicode kind
      (status_output denotes owns optional_status (λ out, (encode_result id None out).1)
        (loan_binding resolve (publish_binding read (status_publisher optional_status publish)))).
  Proof.
    iIntros "#Hloan #Hread #Hpub !>" (p q x k w Hvalid) "Hp Hq Hw".
    iPoseProof ("Hloan" $! (p,q) (x,k) w with "[Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand resolve with "H"). iIntros (args) "(-> & Ha & Hclose & Hw)".
    iApply (publish_optional_run runtime hold denotes owns optional_status read publish (x,k)
      (optional_lookup model kind x k) w (λ _ _, receiver p x ∗ receiver q k)%I with "Hpub").
    iApply (run_effect_wand with "(Hread [//] Ha Hw)"). iIntros (out after _) "[Ha Hv]".
    iFrame "Hv". by iApply "Hclose".
  Qed.
End Export.
