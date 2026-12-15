From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects Attributes Methods Lookup
  VectorArguments MethodLookup.
From SnakeEyes.Iris Require Import Contract Effects Argument Ownership Methods ItemCalls
  Loan Lookup FilteredLookup VectorArguments.

(* The returned callable owns a reference. In the unbound case its
   receiver remains a loan in the caller's argument vector. *)
Definition found_ref {Σ : gFunctors} {Id} (hold : Id -> iProp Σ) (found : Id * bool) :=
  hold found.1.

Section Lookup.
  Context {Σ : gFunctors} `{Countable Id} {W Slot E : Type}.
  Variable attrs : attribute_model W Id Slot E.
  Variable model : method_lookup W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation choice := (lookup_source attrs model).
  Local Notation step := (lookup_method_step attrs model).
  Local Notation source := (method_source Id).
  Local Notation receiver := (Id * Id)%type.
  Local Notation result := (api_result Id E).
  Local Notation answer := (api_result (Id * bool) E).
  Local Notation entry := (binding Σ receiver answer).
  Local Notation refs := (found_ref hold).
  Local Notation selected := (selected_item_spec runtime hold hold).

  Definition bound_binding (get : binding Σ receiver result) : entry :=
    chain_binding get (pure_binding (λ f, (f,false))).

  Lemma bind_result action kind get :
    selected hold choice action kind get -∗
    selected refs choice (λ x k, as_bound (action x k)) kind (bound_binding get).
  Proof.
    iIntros "#Hget !>" (x k w Hchoice) "Hx Hk Hw".
    iApply (run_chain runtime get (pure_binding (λ f, (f,false))) (x,k)
      (action x k) (λ f, succeed (f,false)) w
      (λ out _, hold x ∗ hold k ∗ success_refs hold out)%I with "(Hget [//] Hx Hk Hw) []").
    - by iIntros (e mid _) "($ & $ & _)".
    - iIntros (f mid _) "(Hx & Hk & Hf) Hw". iApply (run_succeed with "Hw"). by iFrame.
  Qed.

  Lemma ordinary_from_get (lookups : lookup_model W Id E) unicode get :
    attribute_access model = attribute_access_from lookups ->
    (∀ x k w, choice x k w = UseAttribute -> unicode w k) ->
    strong_get_spec lookups Attribute runtime unicode (pair_loan hold hold) hold get -∗
    selected hold choice (attribute_access model) UseAttribute get.
  Proof.
    intros Haccess Hvalid. rewrite Haccess.
    iIntros "#Hget !>" (x k w Hchoice) "Hx Hk Hw".
    iPoseProof ("Hget" $! x k w with "[] [Hx Hk] Hw") as "H".
    { iPureIntro. exact (Hvalid _ _ _ Hchoice). } { by iFrame. }
    iApply (run_effect_wand with "H"). iIntros (out after _) "[[$ $] $]".
  Qed.

  Variable acquire : binding Σ Id unit.

  Definition projected_retain : iProp Σ :=
    (□ ∀ x k w f b, ⌜choice x k w = UseProjected f b⌝ -∗
      hold x -∗ hold k -∗ runtime w None -∗ run acquire f (λ _,
        hold x ∗ hold k ∗ hold f ∗ runtime w None))%I.

  Definition projected_binding (f : Id) (b : bool) : entry.
  Proof.
    refine {| run := λ _ Φ, run acquire f (λ _, Φ (Returned (f,b))) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Definition lookup_entries (ordinary generic : binding Σ receiver result)
      (opaque : entry) (kind : source) :=
    match kind with
    | UseAttribute => bound_binding ordinary
    | UseGeneric => bound_binding generic
    | UseProjected f b => projected_binding f b
    | UseOpaque => opaque
    end.

  Lemma implement_method_lookup read ordinary generic opaque :
    item_choice_spec runtime hold hold choice read -∗
    selected hold choice (attribute_access model) UseAttribute ordinary -∗
    selected hold choice (generic_get attrs) UseGeneric generic -∗
    projected_retain -∗ selected refs choice (opaque_method model) UseOpaque opaque -∗
    item_call_spec runtime hold hold refs (get_method attrs model)
      (item_selection read (lookup_entries ordinary generic opaque)).
  Proof.
    iIntros "#Hread #Hordinary #Hgeneric #Hretain #Hopaque".
    iApply (implement_selection runtime hold hold refs choice step with "Hread []").
    iIntros "!>" ([| |f b|]).
    - by iApply (bind_result (attribute_access model) UseAttribute ordinary with "Hordinary").
    - by iApply (bind_result (generic_get attrs) UseGeneric generic with "Hgeneric").
    - iIntros "!>" (x k w Hchoice) "Hx Hk Hw".
      iPoseProof ("Hretain" $! x k w f b with "[//] Hx Hk Hw") as "H".
      iApply (run_wand acquire with "H").
      iIntros (_) "(Hx & Hk & Hf & Hw)". iExists w. by iFrame.
    - by iExact "Hopaque".
  Qed.
End Lookup.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id} {W Slot E : Type}.
  Variable γ : object_names.
  Variable attrs : attribute_model W Id Slot E.
  Variable model : method_lookup W Id E.
  Variable rest : W -> option E -> iProp Σ.

  Definition logical_acquire : binding Σ Id unit.
  Proof.
    refine {| run := λ _ Φ, (|==> Φ tt)%I |}.
    iIntros (x Φ Ψ) "H Hk". iMod "H". iModIntro. by iApply "Hk".
  Defined.

  Lemma root_projected :
    ⊢ projected_retain attrs model (vector_runtime γ (graph attrs) rest) (root γ) logical_acquire.
  Proof.
    iIntros "!>" (x k w f b Hchoice) "Hx Hk Hw".
    iDestruct "Hw" as (roots) "[Hs Hrest]". iDestruct (store_closed with "Hs") as %Hclosed.
    iMod (root_acquire _ _ _ _ (projected_live _ _ _ _ _ _ _ Hclosed Hchoice) with "Hs")
      as "[Hs Hf]". iModIntro. by iFrame.
  Qed.
End Graph.
