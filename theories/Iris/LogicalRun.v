From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects EffectTrace Lookup.
From SnakeEyes.Iris Require Import Contract Effects Reference ObjectCall
  OperatorPhase Publication Lookup LogicalLookup RunLookup.

Section At.
  Context {Σ : gFunctors} {W O E : Type}.
  Variable model : lookup_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation args := (O * O)%type.
  Local Notation receive := (logical_handle hold).
  Local Notation denotes := (@eq (option O)).
  Local Notation names := (λ (_ : W) (_ : O), True).

  Lemma logical_reference x v :
    optional_owned denotes receive x v -∗ ⌜v = x⌝ ∗ accepted_ref hold x.
  Proof.
    destruct x as [x|].
    - iDestruct 1 as (ptr ->) "[-> $]". done.
    - by iIntros "$".
  Qed.

  Variable x k : O.
  Variable w : W.

  Lemma logical_get_at read out after :
    let result := (encode_result Some None out).1 in
    effect_at (get model Item x k) w out after ->
    get_spec model runtime receive names Item (get_entry hold read) -∗
    hold x -∗ hold k -∗ runtime w None -∗
    run (raw_get read) (x,k) (λ v, ⌜v = result⌝ ∗ hold x ∗ hold k ∗
      accepted_ref hold result ∗ runtime after (pending out))%I.
  Proof.
    iIntros (result Hat) "#Hapi Hx Hk Hw".
    iPoseProof (run_get_at model Item runtime receive names denotes receive x k x k w
      (raw_get read) out after I Hat with "Hapi [Hx] [Hk] Hw") as "H"; [by iFrame|by iFrame|].
    iApply (run_wand with "H"). iIntros (v) "([_ Hx] & [_ Hk] & Hv & Hw)".
    iFrame "Hx Hk Hw". rewrite /result. destruct out as [value|e];
      by iApply (logical_reference with "Hv").
  Qed.

  Lemma logical_optional_at read out after :
    let result := (encode_result id None out).1 in
    effect_at (optional_lookup model Item x k) w out after ->
    optional_spec model runtime receive names Item (optional_entry hold read) -∗
    hold x -∗ hold k -∗ runtime w None -∗
    run (raw_optional read) (x,k) (λ pair, ⌜pair = (optional_status out,result)⌝ ∗
      hold x ∗ hold k ∗ accepted_ref hold result ∗ runtime after (pending out))%I.
  Proof.
    iIntros (result Hat) "#Hapi Hx Hk Hw".
    iPoseProof (run_optional_at model Item runtime receive names denotes receive x k x k w
      (raw_optional read) out after I Hat with "Hapi [Hx] [Hk] Hw") as "H"; [by iFrame|by iFrame|].
    iApply (run_wand with "H"). iIntros ([s v]) "([_ Hx] & [_ Hk] & %Hs & Hv & Hw)".
    iDestruct (logical_reference with "Hv") as "[%Hv Hr]". iFrame.
    iPureIntro. simpl in Hs, Hv. by rewrite Hs Hv.
  Qed.

  Lemma logical_presence_at policy (call : binding Σ args (api_result bool E)) out after :
    effect_at (λ before, presence model Item x k before policy) w out after ->
    presence_spec model runtime receive names Item policy call -∗
    hold x -∗ hold k -∗ runtime w None -∗
    run call (x,k) (λ r, ⌜r = out⌝ ∗ hold x ∗ hold k ∗ runtime after (pending out))%I.
  Proof.
    iIntros (Hat) "#Hapi Hx Hk Hw".
    iApply (run_wand call with "(Hapi [//] [Hx] [Hk] Hw)"); [by iFrame|by iFrame|].
    iIntros (r) "H". iDestruct "H" as (last Hrun) "[[[_ Hx] [_ Hk]] Hw]".
    destruct (proj1 (Hat r last) Hrun) as [-> ->]. by iFrame.
  Qed.
End At.
