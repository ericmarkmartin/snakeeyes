From iris.base_logic.lib Require Import iprop.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Objects VectorArguments VectorCall.
From SnakeEyes.Iris Require Import Contract Effects Ownership RootList OperatorPhase
  Methods CallDispatch VectorArguments VectorForward VectorDispatch.

(* A caller lends each value and the optional names tuple. The runtime
   may temporarily root the tuple's elements as well. *)
Definition supplied_refs {Σ : gFunctors} {Id} (hold : Id -> iProp Σ) names (a : vector_args Id) :=
  (([∗ list] x ∈ vector_values a, hold x) ∗ accepted_ref hold names)%I.

Definition name_refs {Σ : gFunctors} {Id} (hold : Id -> iProp Σ) (keys : list Id) :=
  ([∗ list] x ∈ keys, hold x)%I.

Section Keys.
  Context {Σ : gFunctors} `{Countable Id} {W Key Slot E : Type}.
  Variable m : vector_model W Id Key Slot E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable hold : Id -> iProp Σ.
  Local Notation valid w := (valid_vector (name_key m w) (heap_of m w)).
  Local Notation keys := (name_refs hold).
  Local Notation entry := (binding Σ (Id * vector_args Id) (api_result Id E)).
  Variable acquire release : binding Σ (list Id) unit.

  Definition acquire_names_spec : iProp Σ :=
    (□ ∀ names a w, ⌜valid w names a⌝ -∗ runtime w None -∗
      run acquire (vector_keys a) (λ _, keys (vector_keys a) ∗ runtime w None))%I.

  Definition release_names_spec : iProp Σ :=
    (□ ∀ xs w err, keys xs -∗ runtime w err -∗ run release xs (λ _, runtime w err))%I.

  Lemma split_names names a w :
    valid w names a -> vector_refs hold names a ⊣⊢
      supplied_refs hold names a ∗ keys (vector_keys a).
  Proof.
    intros (_ & Hnames & _).
    rewrite /vector_refs /vector_members /supplied_refs /name_refs big_sepL_app.
    destruct names as [x|].
    - by rewrite big_sepL_cons assoc.
    - change (vector_keys a = []) in Hnames. by rewrite Hnames big_sepL_nil /accepted_ref !right_id.
  Qed.

  Definition with_keys (call : entry) : entry.
  Proof.
    refine {| run := λ a Φ, run acquire (vector_keys a.2) (λ _,
        run call a (λ out, run release (vector_keys a.2) (λ _, Φ out))) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H".
    iApply (run_wand with "H"). iIntros (out) "H". iApply (run_wand with "H").
    iIntros (_) "H". by iApply "Hk".
  Defined.

  Definition supplied_vector_spec names kind :=
    guarded_call_spec runtime hold (supplied_refs hold names)
      (λ w f, ready m kind w f names) (perform m kind).

  Lemma implement_keys names kind call :
    acquire_names_spec -∗ release_names_spec -∗
    flat_vector_spec m runtime hold names kind call -∗
    supplied_vector_spec names kind (with_keys call).
  Proof.
    iIntros "#Hacquire #Hrelease #Hcall !>" (f a w Hready) "Hf Ha Hw".
    have Hvalid := proj1 Hready.
    iPoseProof ("Hacquire" $! names a w with "[//] Hw") as "H".
    iApply (run_wand acquire with "H"). iIntros (_) "[Hkeys Hw]".
    iPoseProof ("Hcall" $! f a w with "[//] Hf [Ha Hkeys] Hw") as "H".
    { rewrite (split_names _ _ _ Hvalid). by iFrame. }
    iApply (run_wand call with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[(Hf & Ha & Hv) Hw]".
    iEval (rewrite (split_names _ _ _ Hvalid)) in "Ha". iDestruct "Ha" as "[Ha Hkeys]".
    iApply (run_wand release with "(Hrelease Hkeys Hw)"). iIntros (_) "Hw".
    iExists after. by iFrame.
  Qed.
End Keys.

Section Graph.
  Context `{Countable Id, !objectsG Σ Id} {W Key Slot E : Type}.
  Variable γ : object_names.
  Variable m : vector_model W Id Key Slot E.
  Variable rest : W -> option E -> iProp Σ.
  Local Notation runtime := (vector_runtime γ (heap_of m) rest).

  Definition change_roots : binding Σ (list Id) unit.
  Proof.
    refine {| run := λ _ Φ, (|==> Φ tt)%I |}.
    iIntros (xs Φ Ψ) "H Hk". iMod "H". iModIntro. by iApply "Hk".
  Defined.

  Lemma acquire_name_roots :
    ⊢ acquire_names_spec m runtime (root γ) change_roots.
  Proof.
    iIntros "!>" (names a w Hvalid) "Hw".
    iDestruct "Hw" as (rs) "[Hs Hrest]". iDestruct (store_closed with "Hs") as %Hclosed.
    have Hlive : Forall (live (heap_of m w)) (vector_keys a).
    { destruct Hvalid as (_ & Hnames & _). destruct names as [x|].
      - destruct Hnames as (d & Hd & Hkind).
        apply Forall_lookup. intros i y Hi. by eapply tuple_item_live.
      - change (vector_keys a = []) in Hnames. by rewrite Hnames. }
    iMod (acquire_list_roots _ _ _ _ Hlive with "Hs") as "[Hs Hkeys]". iModIntro. by iFrame.
  Qed.

  Lemma release_name_roots :
    ⊢ release_names_spec runtime (root γ) change_roots.
  Proof.
    iIntros "!>" (xs w err) "Hkeys Hw". iDestruct "Hw" as (rs) "[Hs Hrest]".
    iMod (release_list_roots with "Hs Hkeys") as "Hs". iModIntro. iExists _. by iFrame.
  Qed.
End Graph.
