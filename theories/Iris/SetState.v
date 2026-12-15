From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Effects SequenceStorage DictStorage SetStorage
  LinearSet.
From SnakeEyes.Iris Require Import Contract Argument Ownership SequenceStorage DictStorage SetStorage
  SetExchange GraphIndicator GraphHandles GraphRoots Realization LengthConversion StorageRead
  DictionaryState.

Section State.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id),
            !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ ζ δ : gname.
  Variable target exc : Id.
  Local Notation state := (set_world Id).
  Local Notation store := (set_store γ η κ ζ).
  Local Notation hold := (root γ).
  Local Notation fact := (set_fact γ ζ target 1).
  Implicit Types (w : state) (x key : Id) (err : option Id).

  Definition heap w := sequence_heap (sequence_part (mapping w)).
  Definition extra w : iProp Σ := (
    ⌜consistent (sequence_part (mapping w))⌝ ∗
    ghost_map_auth η 1 (payloads (sequence_part (mapping w))) ∗
    ghost_map_auth κ 1 (dictionaries (mapping w)) ∗ ⌜dict_consistent (mapping w)⌝ ∗
    ghost_map_auth ζ 1 (sets w) ∗ ⌜set_consistent w⌝ ∗
    hold exc ∗ ∃ header p, fact header p)%I.
  Definition set_runtime := indicator_runtime γ δ heap extra.
  Local Notation runtime := set_runtime.

  Lemma state_storage w err :
    runtime w err ⊣⊢ (∃ rs header p, store w rs ∗ fact header p ∗ hold exc ∗ error_slot γ δ err)%I.
  Proof.
    iSplit.
    - iIntros "[Hg [Hv (Hseq & Hp & Hdict & Hvalid & Hsets & Hcons & Hexc & Htarget)]]".
      iDestruct "Hg" as (rs) "[Hs Herr]". iDestruct "Htarget" as (header p) "Htarget".
      iExists rs,header,p. rewrite /set_store /dictionary_store /sequence_store /error_slot. by iFrame.
    - iDestruct 1 as (rs header p)
        "([[[Hseq [Hs Hp]] [Hdict Hvalid]] [Hsets Hcons]] & Htarget & Hexc & [Hv Herr])".
      iSplitL "Hs Herr"; first by iExists rs; iFrame.
      rewrite /indicator_state /extra. by iFrame.
  Qed.

  Lemma current_storage w err :
    runtime w err ⊣⊢ (∃ rs header, store w rs ∗ fact header (current w target) ∗
      hold exc ∗ error_slot γ δ err)%I.
  Proof.
    rewrite state_storage. iSplit.
    - iDestruct 1 as (rs header p) "(Hs & Hx & Hrest)".
      iDestruct (set_lookup with "Hs Hx") as %Hset. rewrite (known_current _ _ _ _ Hset).
      iExists rs,header. by iFrame.
    - iDestruct 1 as (rs header) "H". by iExists rs,header,(current w target).
  Qed.

  Definition read_set {A B} (project : state -> A -> B) : binding Σ A B :=
    storage_read store (λ w a, Some (project w a)).

  Lemma realize_read_set {A B} (project : state -> A -> B) :
    realizable (read_set project).
  Proof. apply realize_storage_read. Qed.

  Lemma read_current {A B} (project : state -> A -> B) arg w err (Φ : B -> iProp Σ) :
    runtime w err -∗ (runtime w err -∗ Φ (project w arg)) -∗ run (read_set project) arg Φ.
  Proof.
    rewrite state_storage. iIntros "H Hk".
    iDestruct "H" as (rs header p) "[Hs Hrest]".
    iApply (run_storage_read store (λ w a, Some (project w a)) w rs arg
      (project w arg) Φ eq_refl with "Hs").
    iIntros "Hs". iApply "Hk". iExists rs,header,p. by iFrame.
  Qed.

  Lemma edit_current {A B}
      (change : A -> set_payload Id -> option (list Id * set_payload Id * list Id * B))
      w err a incoming payload outgoing b (Φ : B -> iProp Σ) :
    change a (current w target) = Some (incoming,payload,outgoing,b) ->
    balanced (current w target) incoming payload outgoing ->
    runtime w err -∗ roots γ incoming -∗
    (runtime (write w target payload) err -∗ roots γ outgoing -∗ Φ b) -∗
    run (edit γ η κ ζ change) (target,a) Φ.
  Proof.
    iIntros (Hchange Hbalance) "Hw Hin Hk". rewrite current_storage.
    iDestruct "Hw" as (rs header) "(Hs & Hx & Hrest)".
    iDestruct (set_lookup with "Hs Hx") as %Hset.
    iApply (run_edit γ η κ ζ change w rs target header _ a _ _ _ b Φ Hchange Hbalance
      with "Hs Hx Hin").
    iIntros "Hs Hx Hout". iApply ("Hk" with "[Hs Hx Hrest] Hout").
    rewrite /write Hset state_storage.
    iExists (transfer rs incoming outgoing),header,payload. by iFrame.
  Qed.

  Lemma reserve_live w err : runtime w err -∗ ⌜live (heap w) exc⌝.
  Proof.
    rewrite state_storage. iDestruct 1 as (rs header p) "(Hs & _ & Hexc & _)".
    by iApply (set_root_live with "Hs Hexc").
  Qed.

  Lemma owned_live w err key : runtime w err -∗ hold key -∗ ⌜live (heap w) key⌝.
  Proof.
    rewrite state_storage. iDestruct 1 as (rs header p) "[Hs _]".
    iIntros "Hv". by iApply (set_root_live with "Hs Hv").
  Qed.

  Lemma deferred_drop :
    ⊢ drop_value_spec runtime hold (λ _ _ before after, after = before) (drop_input γ).
  Proof.
    iIntros "!>" (v err w) "Hv [Hg Hr]". iDestruct "Hg" as (rs) "[Hs He]".
    iApply (run_drop _ _ _ _ _ with "Hs Hv"). iIntros "Hs".
    iExists w. iSplit; first done. by iFrame.
  Qed.
End State.
