From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_var ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Length ContainerSize SequenceStorage DictStorage
  SetStorage SetCount.
From SnakeEyes.Iris Require Import Contract Ownership GraphHandles ContainerSize Realization
  StorageRead SetStorage SetState.

Section Count.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Variable γ : object_names.
  Variable η κ ζ : gname.
  Variable maximum : Z.
  Local Notation store := (set_store γ η κ ζ).
  Local Notation view := (sizes maximum (Id := Id)).

  Definition size := storage_read store (count maximum).
  Lemma realize_size : realizable size.
  Proof. apply realize_storage_read. Qed.

  (* A size read needs only the authoritative set store. Other runtime
     resources can be framed, including ownership of the table itself. *)
  Lemma run_size w rs x n (Φ : length_value maximum -> iProp Σ) :
    count maximum w x = Some n -> store w rs -∗
    (store w rs -∗ Φ n) -∗ run size x Φ.
  Proof. apply run_storage_read. Qed.

  Context `{!ghost_varG Σ (option Id)}.
  Variable δ : gname.
  Variable target exc : Id.
  Local Notation runtime := (set_runtime γ η κ ζ δ target exc).

  Lemma size_correct :
    ⊢ container_size_spec view runtime (graph_handle γ) SetEntries size.
  Proof.
    iIntros "!>" (p x w n Hcount) "[-> Hx] Hw".
    iEval (rewrite state_storage) in "Hw". iDestruct "Hw" as (rs header payload) "[Hs Hrest]".
    iApply (run_size _ _ _ _ _ Hcount with "Hs"). iIntros "Hs".
    iSplit; first done. iSplitL "Hx"; first by iFrame.
    rewrite state_storage. iExists rs,header,payload. by iFrame.
  Qed.
End Count.
