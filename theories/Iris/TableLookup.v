From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Number Mutation HashProbe TableLookup.
From SnakeEyes.Iris Require Import Contract Effects Loan HashProbe Mutation.

Section Tables.
  Context {Σ : gFunctors} {W O P E : Type} {maximum : Z} `{EqDecision O}.
  Variable m : probe_protocol W O P E maximum.
  Variable data : table_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : O -> iProp Σ.
  Local Notation tables := (probed_tables m data).
  Local Notation family := (table_family data).
  Local Notation mutable := (mutable_set data).
  Local Notation pair := (O * O)%type.
  Local Notation hit := (api_result (option O) E).
  Local Notation result := (api_result bool E).
  Local Notation test := (binding Σ pair result).

  Definition table_spec {R} (valid : W -> O -> Prop) (action : O -> O -> effect W R E)
      (entry : binding Σ pair (api_result R E)) : iProp Σ :=
    (□ ∀ x key w, ⌜valid w x⌝ -∗ hold x -∗ hold key -∗ runtime w None -∗
      run_effect runtime entry (x,key) (action x key) w
        (λ _ _, hold x ∗ hold key))%I.

  Definition project_binding (entry : binding Σ pair (api_result (option pair) E))
      (project : pair -> O) : binding Σ pair hit :=
    chain_binding entry (pure_binding (option_map project)).

  Lemma implement_projection kind project entry :
    lookup_spec m kind runtime hold (family kind) entry -∗
    table_spec (family kind) (projected_lookup m kind project) (project_binding entry project).
  Proof.
    iIntros "#Hentry !>" (x key w Hvalid) "Hx Hkey Hw".
    iApply (run_chain with "(Hentry [//] Hx Hkey Hw) []").
    - by iIntros (e mid _) "$".
    - iIntros (pair mid _) "Hrefs Hw". by iApply (run_succeed with "Hw Hrefs").
  Qed.

  Definition key_binding (entry : binding Σ pair hit) : test :=
    chain_binding entry (pure_binding (λ item, match item with Some _ => true | None => false end)).

  Lemma implement_contains kind entry :
    table_spec (family kind) (resident_lookup m kind) entry -∗
    table_spec (family kind) (key_call tables (ContainsKey kind)) (key_binding entry).
  Proof.
    iIntros "#Hentry !>" (x key w Hvalid) "Hx Hkey Hw".
    iApply (run_wand entry with "(Hentry [//] Hx Hkey Hw)"). iIntros (raw) "H".
    iDestruct "H" as (mid Hstep) "[Hrefs Hw]". destruct raw as [[resident|]|e]; iExists mid; iFrame.
    - iPureIntro. eapply KeyHit; [exact Hstep|done].
    - iPureIntro. by apply KeyMissing.
    - iPureIntro. by apply KeyError.
  Qed.

  (* On a collision the stored key need only compare equal to the
     query. The removal primitive takes the resident identity from
     the post-comparison table and accounts for dropping its root. *)
  Definition removal_spec (remove : binding Σ pair unit) : iProp Σ :=
    (□ ∀ x resident w, ⌜mutable w x⌝ -∗
      ⌜∃ value, active_pair (contents m SetTable w x) (resident,value)⌝ -∗
      hold x -∗ runtime w None -∗
      run remove (x,resident) (λ _, ∃ after, ⌜remove_key data x resident w after⌝ ∗
        hold x ∗ runtime after None))%I.

  Definition discard_binding (entry : binding Σ pair hit) (remove : binding Σ pair unit) : test.
  Proof.
    refine {| run := λ a Φ, run entry a (λ out, match out with
    | Returned (Some resident) => run remove (a.1,resident) (λ _, Φ (Returned true))
    | Returned None => Φ (Returned false)
    | Raised e => Φ (Raised e)
    end) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros ([[resident|]|e]) "H".
    - iApply (run_wand remove with "H"). iIntros (u) "H". by iApply "Hk".
    - by iApply "Hk".
    - by iApply "Hk".
  Defined.

  Lemma implement_discard entry remove :
    (forall w x, mutable w x -> family SetTable w x) ->
    (forall w x key resident mid, mutable w x ->
      resident_lookup m SetTable x key w (Returned (Some resident)) mid -> mutable mid x) ->
    table_spec (family SetTable) (resident_lookup m SetTable) entry -∗
    removal_spec remove -∗ table_spec mutable (key_call tables DiscardKey) (discard_binding entry remove).
  Proof.
    intros Hfamily Hstable. iIntros "#Hentry #Hremove !>" (x key w Hmutable) "Hx Hkey Hw".
    iApply (run_wand entry with "(Hentry [] Hx Hkey Hw)"); first by iPureIntro; apply Hfamily.
    iIntros (raw) "H". iDestruct "H" as (mid Hstep) "([Hx Hkey] & Hw)".
    destruct raw as [[resident|]|e].
    - have Hcurrent := Hstable _ _ _ _ _ Hmutable Hstep.
      iPoseProof ("Hremove" $! x resident mid with "[//] [] Hx Hw") as "H".
      { iPureIntro. apply projected_active in Hstep as ([k v] & Hlive & ->). by exists v. }
      iApply (run_wand remove with "H"). iIntros (u) "H".
      iDestruct "H" as (after Hremove) "[Hx Hw]". iExists after. iFrame.
      iPureIntro. eapply KeyHit; [exact Hstep|exact Hremove].
    - iExists mid. iFrame. iPureIntro. by apply KeyMissing.
    - iExists mid. iFrame. iPureIntro. by apply KeyError.
  Qed.

  Context {H : Type}.
  Variable receive : H -> O -> iProp Σ.

  Lemma export_key action resolve entry :
    loan_spec runtime receive hold resolve -∗
    table_spec (table_allowed tables action) (key_call tables action) entry -∗
    key_spec runtime receive tables action (loan_binding (pair_binding resolve resolve) entry).
  Proof.
    iIntros "#Hresolve #Hentry !>" (p q x key w Hvalid) "Hp Hq Hw".
    iPoseProof (loan_pair runtime receive hold receive hold resolve resolve
      with "Hresolve Hresolve") as "#Hpair".
    iPoseProof ("Hpair" $! (p,q) (x,key) w with "[Hp Hq] Hw") as "H"; first by iFrame.
    iApply (run_wand (pair_binding resolve resolve) with "H").
    iIntros (args) "(-> & [Hx Hkey] & Hclose & Hw)".
    iApply (run_wand entry with "(Hentry [//] Hx Hkey Hw)"). iIntros (out) "H".
    iDestruct "H" as (after Hcall) "[Hrefs Hw]".
    iExists after. iFrame. iSplit; first done. by iApply "Hclose".
  Qed.
End Tables.
