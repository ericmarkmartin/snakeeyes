From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Objects Number SequenceStorage DictStorage
  Lookup IdentityTable DictStorageUpdate DictStorageLookup.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles GraphIndicator DictionaryState
  Loan Publication OptionalPublication StatusOutput OptionalObject Reference Dictionary DictionaryProbe
  DictStorageLookup.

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
  Local Notation reads := (dictionary_reads target exc common).
  Local Notation receive := (graph_handle γ).
  Local Notation denotes := (@eq (option Id)).
  Local Notation address := (λ (_ : dictionary_world Id) (x : Id), x).
  Local Notation live_at := (λ w : dictionary_world Id, live (heap w)).
  Local Notation read := (lookup γ η κ common).
  Local Notation item := (λ out : api_result (option Id) Id, (encode_result id None out).1).
  Local Notation runtime := (dictionary_runtime γ η κ δ target exc).
  Local Notation hold := (root γ).

  Definition retain : binding Σ Id unit.
  Proof.
    refine {| run := λ v Φ, run (graph_pin γ) (Some v) (λ _, Φ tt) |}.
    iIntros (v Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (r) "H". by iApply "Hk".
  Defined.

  Lemma retain_correct :
    ⊢ DictionaryProbe.retain_spec m runtime hold retain.
  Proof.
    iIntros "!>" (x v w Hitem) "Hx Hw".
    iDestruct (active_live γ η κ δ target exc common w x v None Hitem with "Hw") as %Hlive.
    iApply (pin_live _ _ _ _ _ _ _ _ _ _ Hlive with "Hw"). iIntros "Hw Hv". by iFrame.
  Qed.

  Definition raw_reference := loan_binding (pair_binding identity_binding identity_binding)
    (publish_binding (acquire_binding read retain) (status_publisher optional_status publish)).
  Definition reference := status_output denotes receive optional_status item raw_reference.

  Lemma reference_correct :
    ⊢ ref_spec reads runtime receive reference.
  Proof.
    iApply (export_dictionary_ref m data (λ _, false) no_failure no_failure runtime hold
      receive receive denotes identity_binding read retain publish with "[] [] [] []").
    - iApply logical_loan.
    - iApply lookup_correct.
    - iApply retain_correct.
    - iApply (publish_optional runtime hold denotes receive None publish_logical eq_refl with "[]").
      iApply logical_publication.
  Qed.

  Lemma promote_correct :
    ⊢ promote_spec runtime denotes receive live_at address (graph_pin γ).
  Proof.
    exact (graph_promote_spec γ heap (indicator_state δ (extra γ η κ target exc))).
  Qed.

  Lemma release_correct :
    ⊢ release_spec runtime denotes receive deferred_release (graph_drop γ).
  Proof.
    exact (graph_release_spec γ heap (indicator_state δ (extra γ η κ target exc))).
  Qed.
End Storage.
