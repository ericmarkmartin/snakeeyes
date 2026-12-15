From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number Mutation Dictionary Lookup HashProbe TableLookup.
From SnakeEyes.Iris Require Import Contract Effects Methods OperatorPhase Reference Publication
  ExceptionFilter OptionalPublication StatusOutput Loan HashProbe TableLookup Keyed Dictionary.

Section Dictionary.
  Context {Σ : gFunctors} {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable data : table_model W O E.
  Variable is_key_error : E -> bool.
  Variable report clear : E -> W -> W -> Prop.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation hash := (hash_value maximum).
  Local Notation pair := (O * O)%type.
  Local Notation result := (api_result (option O) E).
  Local Notation entry := (binding Σ pair result).
  Local Notation family := (table_family data Dictionary).
  Local Notation tables := (probed_dictionary m data is_key_error report clear).
  Local Notation spec := (table_spec runtime hold family).
  Local Notation legacy := (legacy_get m is_key_error report clear).
  Local Notation active w x := (active_pair (contents m Dictionary w x)).

  Definition unraisable_spec (write : binding Σ E unit) : iProp Σ :=
    (□ ∀ e w, runtime w (Some e) -∗
      run write e (λ _, ∃ after, ⌜report e w after⌝ ∗ runtime after None))%I.

  Definition legacy_binding (hash_key : binding Σ O (api_result hash E))
      (find : binding Σ (pair * hash) (api_result (option pair) E))
      (write : binding Σ E unit) (test : binding Σ E bool) (dismiss : binding Σ E unit) : entry.
  Proof.
    refine {| run := λ a Φ, run hash_key a.2 (λ out, match out with
      | Raised e => run write e (λ _, Φ (Returned None))
      | Returned h => run find (a,h) (λ hit, match hit with
        | Returned item => Φ (Returned (option_map snd item))
        | Raised e => run test e (λ silent, run (if silent then dismiss else write)
            e (λ _, Φ (Returned None)))
        end)
      end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([h|e]) "H".
    - iApply (run_wand with "H"). iIntros ([item|e]) "H"; first by iApply "Hk".
      iApply (run_wand with "H"). iIntros (b) "H".
      iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
    - iApply (run_wand with "H"). iIntros (u) "H". by iApply "Hk".
  Defined.

  Lemma implement_legacy hash_key find write test dismiss :
    hash_safe m family ->
    unary_spec runtime (logical_handle hold) (compute_hash m) hash_key -∗
    known_spec m Dictionary runtime hold family find -∗
    unraisable_spec write -∗ exception_test_spec runtime is_key_error test -∗
    exception_clear_spec runtime is_key_error clear dismiss -∗
    spec legacy (legacy_binding hash_key find write test dismiss).
  Proof.
    intros Hsafe. iIntros "#Hhash #Hfind #Hwrite #Htest #Hdismiss !>" (x key w Hvalid) "Hx Hkey Hw".
    iApply (run_unary _ _ _ hash_key key key w with "Hhash [Hkey] Hw"); first by iFrame.
    iIntros (raw mid Hhash) "[_ Hkey] Hw". destruct raw as [h|e].
    - have Htable := Hsafe _ _ _ _ _ Hvalid Hhash.
      iPoseProof ("Hfind" $! x key h mid with "[//] Hx Hkey Hw") as "H".
      iApply (run_wand find with "H"). iIntros (out) "H".
      iDestruct "H" as (first Hprobe) "([Hx Hkey] & Hw)". destruct out as [item|e].
      + iExists first. iFrame. iPureIntro. apply LegacyResult.
        apply chain_returned. exists item, first. split; last done.
        apply chain_returned. by exists h, mid.
      + iApply (run_wand test with "(Htest Hw)"). iIntros (b) "(-> & Hw)".
        destruct (is_key_error e) eqn:Hkeyerror.
        * iApply (run_wand dismiss with "(Hdismiss [//] Hw)"). iIntros (u) "H".
          iDestruct "H" as (after Hdismiss) "Hw". iExists after. iFrame. iPureIntro.
          eapply LegacyComparison; [exact Hhash|exact Hprobe|].
          by rewrite /comparison_suppression Hkeyerror.
        * iApply (run_wand write with "(Hwrite Hw)"). iIntros (u) "H".
          iDestruct "H" as (after Hwrite) "Hw". iExists after. iFrame. iPureIntro.
          eapply LegacyComparison; [exact Hhash|exact Hprobe|].
          by rewrite /comparison_suppression Hkeyerror.
    - iApply (run_wand write with "(Hwrite Hw)"). iIntros (u) "H".
      iDestruct "H" as (after Hwrite) "Hw". iExists after. iFrame. iPureIntro.
      eapply LegacyHash; eassumption.
  Qed.

  Lemma legacy_contract read :
    spec legacy read -∗ spec (dict_get tables Suppress) read.
  Proof.
    iIntros "#Hread !>" (x key w Hvalid) "Hx Hkey Hw".
    iApply (run_wand read with "(Hread [//] Hx Hkey Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
    iPureIntro. by apply legacy_refines.
  Qed.

  Lemma checked_contract read :
    spec (value_lookup m) read -∗ spec (dict_get tables Checked) read.
  Proof.
    iIntros "#Hread !>" (x key w Hvalid) "Hx Hkey Hw".
    iApply (run_wand read with "(Hread [//] Hx Hkey Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
    iPureIntro. by apply checked_lookup.
  Qed.

  Context {H V : Type}.
  Variable receive owns : H -> O -> iProp Σ.
  Variable denotes : V -> option H -> Prop.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> H.
  Local Notation item := (λ out : result, (encode_result id None out).1).

  Definition active_item w x (which : option O) :=
    match which with
    | Some v => exists resident, active w x (resident,v)
    | None => True
    end.

  Lemma borrowed_active policy x key w out after :
    dict_get tables policy x key w out after -> active_item after x (item out).
  Proof.
    intros Hget. destruct Hget as [[v|] after Hlookup| |]; try done.
    exact (value_active m x key w v after Hlookup).
  Qed.

  Definition address_spec (publish : binding Σ result V) : iProp Σ :=
    (□ ∀ x out w, ⌜active_item w x (item out)⌝ -∗ hold x -∗ runtime w (pending out) -∗
      run publish out (λ v, ⌜current_borrow denotes live address w (item out) v⌝ ∗
        hold x ∗ runtime w (pending out)))%I.

  Definition observed action :=
    borrow_spec runtime receive receive (λ w x (_ : O), family w x) denotes live address action.

  Lemma export_observation (action : O -> O -> effect W (option O) E) resolve read publish :
    (forall x key w out after, action x key w out after -> active_item after x (item out)) ->
    loan_spec runtime receive hold resolve -∗ spec action read -∗
    address_spec publish -∗
    observed action
      (loan_binding (pair_binding resolve resolve) (publish_binding read publish)).
  Proof.
    intros Hactive_at. iIntros "#Hresolve #Hread #Hpub !>" ([p q] [x key] w Hvalid) "[Hp Hq] Hw".
    iPoseProof (loan_pair runtime receive hold receive hold resolve resolve
      with "Hresolve Hresolve") as "#Hpair".
    iPoseProof ("Hpair" $! (p,q) (x,key) w with "[Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand (pair_binding resolve resolve) with "H").
    iIntros (args) "(-> & [Hx Hkey] & Hclose & Hw)".
    iPoseProof ("Hread" $! x key w with "[//] Hx Hkey Hw") as "H".
    iApply (run_wand read with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hget) "([Hx Hkey] & Hw)".
    have Hactive := Hactive_at _ _ _ _ _ Hget.
    iApply (run_wand publish with "(Hpub [//] Hx Hw)"). iIntros (v) "(%Hv & Hx & Hw)".
    iSplitL "Hclose Hx Hkey"; first by iApply "Hclose"; iFrame.
    iExists out, after. by iFrame.
  Qed.

  Lemma export_borrow policy resolve read publish :
    loan_spec runtime receive hold resolve -∗ spec (dict_get tables policy) read -∗
    address_spec publish -∗
    get_spec tables runtime receive denotes live address policy
      (loan_binding (pair_binding resolve resolve) (publish_binding read publish)).
  Proof. exact (export_observation _ _ _ _ (borrowed_active policy)). Qed.

  Lemma export_legacy resolve read publish :
    loan_spec runtime receive hold resolve -∗ spec legacy read -∗
    address_spec publish -∗
    observed legacy (loan_binding (pair_binding resolve resolve) (publish_binding read publish)).
  Proof.
    apply export_observation. intros x key w out after Hstep.
    apply (borrowed_active Suppress x key w). by apply legacy_refines.
  Qed.

  Lemma legacy_public entry :
    observed legacy entry -∗ get_spec tables runtime receive denotes live address Suppress entry.
  Proof.
    iIntros "#Hread !>" (args objs w Hvalid) "Hargs Hw".
    iApply (run_wand entry with "(Hread [//] Hargs Hw)"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hstep) "[Hv Hw]". iExists out, after. iFrame.
    iPureIntro. by apply legacy_refines.
  Qed.

  Definition retain_spec (retain : binding Σ O unit) : iProp Σ :=
    (□ ∀ x v w, ⌜active_item w x (Some v)⌝ -∗ hold x -∗ runtime w None -∗
      run retain v (λ _, hold x ∗ hold v ∗ runtime w None))%I.

  Definition acquire_binding (read : entry) (retain : binding Σ O unit) : entry.
  Proof.
    refine {| run := λ a Φ, run read a (λ out, match out with
    | Returned (Some v) => run retain v (λ _, Φ out)
    | _ => Φ out
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand read with "H"). iIntros ([[v|]|e]) "H".
    - iApply (run_wand retain with "H"). iIntros (u) "H". by iApply "Hk".
    - by iApply "Hk".
    - by iApply "Hk".
  Defined.

  Lemma acquire_value read retain :
    spec (value_lookup m) read -∗ retain_spec retain -∗
    □ ∀ x key w, ⌜family w x⌝ -∗ hold x -∗ hold key -∗ runtime w None -∗
      run_effect runtime (acquire_binding read retain) (x,key) (value_lookup m x key) w
        (λ out _, (hold x ∗ hold key) ∗ success_refs (accepted_ref hold) out).
  Proof.
    iIntros "#Hread #Hretain !>" (x key w Hvalid) "Hx Hkey Hw".
    iApply (run_wand read with "(Hread [//] Hx Hkey Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "([Hx Hkey] & Hw)".
    destruct out as [[v|]|e].
    - have Hactive := value_active m x key w v after Hstep.
      iPoseProof ("Hretain" $! x v after with "[//] Hx Hw") as "H".
      iApply (run_wand retain with "H"). iIntros (u) "(Hx & Hv & Hw)".
      iExists after. by iFrame.
    - iExists after. by iFrame.
    - iExists after. by iFrame.
  Qed.

  Lemma export_dictionary_ref resolve read retain publish :
    loan_spec runtime receive hold resolve -∗ spec (value_lookup m) read -∗
    retain_spec retain -∗ optional_publication_spec runtime hold denotes owns publish -∗
    ref_spec tables runtime receive
      (status_output denotes owns optional_status item
        (loan_binding (pair_binding resolve resolve)
          (publish_binding (acquire_binding read retain) (status_publisher optional_status publish)))).
  Proof.
    iIntros "#Hresolve #Hread #Hretain #Hpub !>" (p q x key w Hvalid) "Hp Hq Hw".
    iPoseProof (loan_pair runtime receive hold receive hold resolve resolve
      with "Hresolve Hresolve") as "#Hpair".
    iPoseProof ("Hpair" $! (p,q) (x,key) w with "[Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand (pair_binding resolve resolve) with "H").
    iIntros (args) "(-> & [Hx Hkey] & Hclose & Hw)".
    iApply (publish_optional_run runtime hold denotes owns optional_status
      (acquire_binding read retain) publish (x,key) (value_lookup m x key) w
      (λ _ _, receive p x ∗ receive q key)%I with "Hpub").
    iPoseProof (acquire_value read retain with "Hread Hretain") as "#Hacquire".
    iApply (run_effect_wand with "(Hacquire [//] Hx Hkey Hw)").
    iIntros (out after _) "[Hrefs Hv]". iFrame "Hv". by iApply "Hclose".
  Qed.
End Dictionary.
