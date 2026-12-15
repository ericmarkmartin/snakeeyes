From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Number SequenceStorage DictStorage
  Mutation HashProbe Dictionary TableLookup IdentityTable DictStorageUpdate DictStorageLookup.
From SnakeEyes.Iris Require Import Contract Ownership SequenceStorage DictStorage GraphHandles
  DictionaryState HashProbe Loan Publication OptionalPublication Reference Dictionary Mutation
  TableLookup DictionaryProbe DictStorageRead.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable target exc : Id.
  Context {maximum : Z}.
  Variable common : hash_value maximum.
  Local Notation m := (direct exc common).
  Local Notation data := (family target).
  Local Notation valid := (allowed target).
  Local Notation reads := (dictionary_reads target exc common).
  Local Notation receive := (graph_handle γ).
  Local Notation denotes := (@eq (option Id)).
  Local Notation address := (λ (_ : dictionary_world Id) (x : Id), x).
  Local Notation live_at := (λ w : dictionary_world Id, live (heap w)).
  Local Notation runtime := (dictionary_runtime γ η κ δ target exc).
  Local Notation hold := (root γ).

  Definition row : binding Σ (Id * Id) (api_result (option (Id * Id)) Id) :=
    lookup_binding (hash_key common) (find_row γ η κ).
  Definition lookup := project_binding row snd.
  Definition contains := loan_binding (pair_binding identity_binding identity_binding)
    (key_binding (project_binding row fst)).

  Lemma row_correct :
    ⊢ lookup_spec m Dictionary runtime hold valid row.
  Proof.
    iApply (implement_lookup m Dictionary runtime hold valid _ _ (safe_hash target exc common)
      with "[] []").
    - iApply hash_correct.
    - iApply find_correct.
  Qed.

  Lemma lookup_correct :
    ⊢ table_spec runtime hold valid (value_lookup m) lookup.
  Proof.
    iApply (implement_projection m data runtime hold Dictionary snd with "[]").
    iApply row_correct.
  Qed.

  Lemma contains_correct :
    ⊢ key_spec runtime receive (tables target exc common) (ContainsKey Dictionary) contains.
  Proof.
    iApply (export_key m data runtime hold receive (ContainsKey Dictionary) identity_binding
      (key_binding (project_binding row fst)) with "[] []").
    - iApply logical_loan.
    - iApply (implement_contains m data runtime hold Dictionary with "[]").
      iApply (implement_projection m data runtime hold Dictionary fst with "[]").
      iApply row_correct.
  Qed.

  Lemma active_live w x v err :
    active_item m w x (Some v) -> runtime w err -∗ ⌜live_at w v⌝.
  Proof.
    intros Hitem. rewrite state_storage. iDestruct 1 as (rs header xs) "[Hs _]".
    iDestruct "Hs" as "([_ [Hs _]] & _ & %Hdict)".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iPureIntro. exact (active_value exc common w x v Hclosed Hdict Hitem).
  Qed.

  Lemma lookup_borrow policy :
    ⊢ table_spec runtime hold valid (dict_get reads policy) lookup.
  Proof.
    iIntros "!>" (x key w Hvalid) "Hx Hk Hw".
    iPoseProof (lookup_correct $! x key w with "[//] Hx Hk Hw") as "H".
    iApply (run_wand lookup with "H"). iIntros (out) "H".
    iDestruct "H" as (after Hstep) "[Hrefs Hw]". iExists after. iFrame.
    iPureIntro. apply get_exact.
    by apply (value_exact target exc common w x key out after).
  Qed.

  Definition publish : binding Σ (api_result (option Id) Id) (option Id) :=
    optional_publisher None publish_logical.

  Lemma address_correct :
    ⊢ address_spec m runtime hold denotes live_at address publish.
  Proof.
    iIntros "!>" (x [[v|]|e] w Hitem) "Hx Hw"; [|by iFrame|by iFrame].
    iDestruct (active_live w x v None Hitem with "Hw") as %Hlive. by iFrame.
  Qed.

  Definition borrow := loan_binding (pair_binding identity_binding identity_binding)
    (publish_binding lookup publish).

  Lemma borrow_correct policy :
    ⊢ get_spec reads runtime receive denotes live_at address policy borrow.
  Proof.
    iApply (export_borrow m data (λ _, false) no_failure no_failure runtime hold
      receive denotes live_at address policy identity_binding lookup publish with "[] [] []").
    - iApply logical_loan.
    - iApply lookup_borrow.
    - iApply address_correct.
  Qed.
End Storage.
