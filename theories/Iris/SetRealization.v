From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Number SequenceStorage DictStorage SetStorage.
From SnakeEyes.Iris Require Import Contract Ownership GraphIndicator Realization RealizeEffects
  RealizePublication DictRealization DictLookupRealization DictionaryState ObjectCall GraphHandles
  SetExchange SetState SetQuery LinearAdd LinearRemoval RealizeSet.

Section Realization.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Context {maximum : Z}.
  Variable common : hash_value maximum.

  Lemma realize_query : realizable (query γ η κ ζ common (Id := Id) (Σ := Σ)).
  Proof. apply realize_lookup; [apply realize_pure|apply realize_read_set]. Qed.

  Lemma realize_resident : realizable (resident γ η κ ζ common (Id := Id) (Σ := Σ)).
  Proof. apply realize_chain; [apply realize_query|apply realize_pure]. Qed.

  Lemma realize_contains : realizable (contains γ η κ ζ common (Id := Id) (Σ := Σ)).
  Proof.
    apply realize_loan; first by apply realize_pair; apply realize_identity.
    apply realize_chain; [apply realize_resident|apply realize_pure].
  Qed.

  Lemma realize_insert : realizable (insert γ η κ ζ common (Id := Id) (Σ := Σ)).
  Proof.
    apply RealizeSet.realize_add.
    - apply realize_pure.
    - apply DictLookupRealization.realize_retain.
    - apply realize_read_set.
    - apply RealizeSet.realize_commit.
      + apply realize_reindex, realize_edit.
      + apply realize_edit.
      + apply realize_drop_input.
  Qed.

  Lemma realize_add : realizable (add γ η κ ζ common (Id := Id) (Σ := Σ)).
  Proof.
    apply realize_loan; first by apply realize_pair; apply realize_identity.
    apply realize_insert.
  Qed.

  Lemma realize_clear : realizable (clear γ η κ ζ (Id := Id) (Σ := Σ)).
  Proof.
    apply realize_loan; first apply realize_identity. apply realize_loan.
    - apply realize_reindex, realize_edit.
    - apply realize_drain, realize_drop_input.
  Qed.

  Lemma realize_discard : realizable (discard γ η κ ζ common (Id := Id) (Σ := Σ)).
  Proof.
    apply realize_loan; first by apply realize_pair; apply realize_identity.
    apply RealizeSet.realize_discard; first apply realize_resident.
    apply realize_detach; [apply realize_edit|apply realize_drop_input].
  Qed.

  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable exc : Id.

  Lemma realize_raise_empty : realizable (raise_empty γ δ exc (Σ := Σ)).
  Proof.
    iIntros (u Φ) "H". iMod (realize_raise γ δ (Some exc) _ with "H") as (_) "H". by iExists exc.
  Qed.

  Lemma realize_pop : realizable (pop γ η κ ζ δ exc (Σ := Σ)).
  Proof.
    apply realize_loan; first apply realize_identity.
    apply realize_publication; last apply realize_logical.
    apply RealizeSet.realize_pop; [apply realize_read_set|apply realize_edit|apply realize_raise_empty].
  Qed.

  Lemma realize_owned_pop :
    realizable (owned_binding (@eq (option Id)) (graph_handle γ)
      (pop γ η κ ζ δ exc (Σ := Σ)) (E := Id)).
  Proof. apply realize_owned, realize_pop. Qed.
End Realization.
