From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects SequenceStorage DictStorage.
From SnakeEyes.Iris Require Import Contract Argument Ownership SequenceStorage DictStorage
  GraphIndicator GraphHandles GraphRoots Realization LengthConversion StorageRead.

Section Projection.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Local Notation state := (dictionary_world Id).

  (* Read the authoritative cells directly. No dictionary payload or
     stale table assertion escapes the projection. *)
  Definition read_dictionary {A B} (project : state -> A -> B) : binding Σ A B :=
    storage_read (dictionary_store γ η κ) (λ w a, Some (project w a)).

  Lemma realize_read_dictionary {A B} (project : state -> A -> B) :
    realizable (read_dictionary project).
  Proof. apply realize_storage_read. Qed.
End Projection.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable target exc : Id.
  Local Notation state := (dictionary_world Id).
  Implicit Types (w : state) (err : option Id) (key v : Id).

  Definition heap w := sequence_heap (sequence_part w).
  Definition extra w : iProp Σ := (
    ⌜consistent (sequence_part w)⌝ ∗ ghost_map_auth η 1 (payloads (sequence_part w)) ∗
    ghost_map_auth κ 1 (dictionaries w) ∗ ⌜dict_consistent w⌝ ∗
    root γ exc ∗ ∃ header xs, dictionary_fact γ κ target 1 header xs)%I.
  Definition dictionary_runtime := indicator_runtime γ δ heap extra.
  Local Notation runtime := dictionary_runtime.

  Lemma state_storage w err :
    runtime w err ⊣⊢ (∃ rs header xs, dictionary_store γ η κ w rs ∗
      dictionary_fact γ κ target 1 header xs ∗ root γ exc ∗ error_slot γ δ err)%I.
  Proof.
    iSplit.
    - iIntros "[Hg [Hv (Hseq & Hp & Hdict & Hvalid & Hexc & Htarget)]]".
      iDestruct "Hg" as (rs) "[Hs Herr]". iDestruct "Htarget" as (header xs) "Htarget".
      iExists rs,header,xs. rewrite /dictionary_store /sequence_store /error_slot. by iFrame.
    - iDestruct 1 as (rs header xs) "([ [Hseq [Hs Hp]] [Hdict Hvalid]] & Htarget & Hexc & [Hv Herr])".
      iSplitL "Hs Herr"; first by iExists rs; iFrame.
      rewrite /indicator_state /extra. by iFrame.
  Qed.

  Lemma reserve_live w err : runtime w err -∗ ⌜live (heap w) exc⌝.
  Proof.
    rewrite state_storage. iDestruct 1 as (rs header xs) "(Hs & _ & Hexc & _)".
    by iApply (dictionary_root_live with "Hs Hexc").
  Qed.

  Lemma read_current {A B} (project : state -> A -> B) arg w err (Φ : B -> iProp Σ) :
    runtime w err -∗ (runtime w err -∗ Φ (project w arg)) -∗
    run (read_dictionary γ η κ project) arg Φ.
  Proof.
    rewrite state_storage. iIntros "H Hk".
    iDestruct "H" as (rs header xs) "[Hs Hrest]".
    iApply (run_storage_read (dictionary_store γ η κ) (λ w a, Some (project w a))
      w rs arg (project w arg) Φ eq_refl with "Hs").
    iIntros "Hs". iApply "Hk". iExists rs,header,xs. by iFrame.
  Qed.

  Lemma owned_live w err v : runtime w err -∗ root γ v -∗ ⌜live (heap w) v⌝.
  Proof.
    rewrite state_storage. iDestruct 1 as (rs header xs) "[Hs _]".
    iIntros "Hv". by iApply (dictionary_root_live with "Hs Hv").
  Qed.

  Lemma pin_live w err v (Φ : option Id -> iProp Σ) :
    live (heap w) v -> runtime w err -∗
    (runtime w err -∗ root γ v -∗ Φ (Some v)) -∗ run (graph_pin γ) (Some v) Φ.
  Proof.
    iIntros (Hlive) "[Hg Hr] Hk". iDestruct "Hg" as (rs) "[Hs He]".
    iApply (run_pin _ _ _ _ _ Hlive with "Hs"). iIntros "Hs Hv".
    iApply ("Hk" with "[Hs Hr He] Hv"). by iFrame.
  Qed.

  Definition retain_inputs : binding Σ (Id * Id) unit.
  Proof.
    refine {| run := λ a Φ, run (graph_pin γ) (Some a.1)
      (λ _, run (graph_pin γ) (Some a.2) (λ _, Φ tt)) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H").
    iIntros (u) "H". iApply (run_wand with "H"). iIntros (v) "H". by iApply "Hk".
  Defined.

  Lemma realize_retain_inputs : realizable retain_inputs.
  Proof.
    iIntros ([key v] Φ) "H".
    iMod (realize_pin γ (Some key) _ with "H") as (_) "H".
    iMod (realize_pin γ (Some v) _ with "H") as (_) "H". by iExists tt.
  Qed.

  Definition drop_input := reindex_binding (graph_drop γ) (@Some Id).
  Lemma realize_drop_input : realizable drop_input.
  Proof. intros v. apply (realize_drop γ (Some v)). Qed.

  Lemma deferred_drop :
    ⊢ drop_value_spec runtime (root γ) (λ _ _ before after, after = before) drop_input.
  Proof.
    iIntros "!>" (v err w) "Hv [Hg Hr]". iDestruct "Hg" as (rs) "[Hs He]".
    iApply (run_drop _ _ _ _ _ with "Hs Hv"). iIntros "Hs".
    iExists w. iSplit; first done. by iFrame.
  Qed.

  Definition reject_missing : binding Σ Id (api_result unit Id).
  Proof.
    refine {| run := λ _ Φ, run (graph_raise γ δ) (Some exc) (λ _, Φ (Raised exc)) |}.
    iIntros (a Φ Ψ) "H Hk". iApply (run_wand with "H"). iIntros (_) "H". by iApply "Hk".
  Defined.

  Lemma realize_reject : realizable reject_missing.
  Proof.
    iIntros (key Φ) "H". iMod (realize_raise γ δ (Some exc) _ with "H") as (_) "H".
    by iExists (Raised exc).
  Qed.
End Storage.
