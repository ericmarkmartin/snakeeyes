From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map ghost_var.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Number SequenceStorage DictStorage DictUpdate.
From SnakeEyes.Iris Require Import Contract Ownership Realization ReleaseAll DictUpdate
  DictionaryState DictStorageRead DictExchange DictStorageUpdate.

Section General.
  Context {Σ : gFunctors} {O E : Type} {maximum : Z}.
  Local Notation hash := (hash_value maximum).
  Local Notation status := (api_result unit E).
  Local Notation arg := (O * option O * O)%type.
  Local Notation dest := (destination O E maximum).

  Lemma realize_drain (drop : binding Σ O unit) :
    realizable drop -> realizable (drain_binding drop).
  Proof.
    intros Hdrop items Φ. induction items as [|obj rest IH]; iIntros "H".
    - by iExists tt.
    - iMod (Hdrop obj _ with "H") as (u) "H". by iApply IH.
  Qed.

  Lemma realize_prepare (take : binding Σ (O * O) unit) :
    realizable take -> realizable (prepare_binding take).
  Proof.
    iIntros (Htake [key [v|]] Φ) "H"; last by iExists tt.
    by iApply (Htake (key,v)).
  Qed.

  Lemma realize_shortcut (check : binding Σ O bool) :
    realizable check -> realizable (shortcut_binding check).
  Proof.
    iIntros (Hcheck [x [v|]] Φ) "H"; last by iExists false.
    by iApply (Hcheck x).
  Qed.

  Lemma realize_search (hash_key : binding Σ O (api_result hash E))
      (check : binding Σ O bool)
      (find : binding Σ (O * O * hash) (api_result (option (O * O)) E)) :
    realizable hash_key -> realizable check -> realizable find ->
    realizable (search_binding hash_key check find).
  Proof.
    iIntros (Hhash Hcheck Hfind [[x value] key] Φ) "H".
    iMod (Hhash key _ with "H") as ([h|e]) "H"; last by iExists (HashFailed e).
    iMod (realize_shortcut _ Hcheck (x,value) _ with "H") as ([]) "H";
      first by iExists (EmptyKeys h).
    iMod (Hfind (x,key,h) _ with "H") as (out) "H". by iExists (Probed h out).
  Qed.

  Lemma realize_commit (insert : binding Σ (O * O * O * hash) status)
      (reject_key : binding Σ O status)
      (replace : binding Σ (O * O * O * option O) unit) :
    realizable insert -> realizable reject_key -> realizable replace ->
    realizable (commit_binding insert reject_key replace).
  Proof.
    iIntros (Hadd Hmiss Hchange [[[x value] key] [e|h|h [[[resident old]|]|err]]] Φ) "H".
    - by iExists (Raised e).
    - destruct value as [v|]; [by iApply (Hadd (x,key,v,h))|by iApply (Hmiss key)].
    - iMod (Hchange (x,resident,old,value) _ with "H") as (u) "H". by iExists (Returned tt).
    - destruct value as [v|]; [by iApply (Hadd (x,key,v,h))|by iApply (Hmiss key)].
    - by iExists (Raised err).
  Qed.

  Lemma realize_update (take : binding Σ (O * O) unit)
      (inspect : binding Σ arg dest) (install : binding Σ (arg * dest) status)
      (drop : binding Σ O unit) :
    realizable take -> realizable inspect -> realizable install -> realizable drop ->
    realizable (update_binding take inspect install drop).
  Proof.
    iIntros (Htake Hinspect Hinstall Hdrop [[x value] key] Φ) "H".
    iMod (realize_prepare _ Htake (key,value) _ with "H") as (u) "H".
    iMod (Hinspect (x,value,key) _ with "H") as (d) "H".
    iMod (Hinstall (x,value,key,d) _ with "H") as (out) "H".
    iMod (realize_drain _ Hdrop (releases key value d out) _ with "H") as (u') "H".
    by iExists out.
  Qed.
End General.


Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_varG Σ (option Id)}.
  Variable γ : object_names.
  Variable η κ δ : gname.
  Variable exc : Id.
  Context {maximum : Z}.
  Variable common : hash_value maximum.

  Lemma realize_insert : realizable (insert γ η κ (maximum := maximum) (Id := Id) (Σ := Σ)).
  Proof.
    iIntros ([[[x key] v] h] Φ) "H".
    iMod (realize_exchange γ η κ (x,key,None,Some v) _ with "H") as (u) "H".
    by iExists (Returned tt).
  Qed.

  Lemma realize_replace : realizable (replace γ η κ (Id := Id) (Σ := Σ)).
  Proof.
    intros [[[x key] old] value] Φ. apply (realize_exchange γ η κ (x,key,Some old,value)).
  Qed.

  Lemma realize_storage_search : realizable (storage_search γ η κ common (Id := Id) (Σ := Σ)).
  Proof.
    apply realize_search.
    - iIntros (key Φ) "H". by iExists (Returned common).
    - apply realize_read_dictionary.
    - apply realize_read_dictionary.
  Qed.

  Lemma realize_storage_commit :
    realizable (storage_commit γ η κ δ exc (maximum := maximum) (Σ := Σ)).
  Proof.
    apply realize_commit; [apply realize_insert|apply realize_reject|apply realize_replace].
  Qed.

  Lemma realize_storage_update : realizable (storage_update γ η κ δ exc common (Σ := Σ)).
  Proof.
    apply realize_update; [apply realize_retain_inputs|apply realize_storage_search|
      apply realize_storage_commit|apply realize_drop_input].
  Qed.

  Lemma realize_set : realizable (set_entry γ η κ δ exc common (Σ := Σ)).
  Proof.
    intros [[x key] v] Φ. apply (realize_storage_update (x,Some v,key)).
  Qed.

  Lemma realize_delete : realizable (delete_entry γ η κ δ exc common (Σ := Σ)).
  Proof.
    intros [x key] Φ. apply (realize_storage_update (x,None,key)).
  Qed.
End Storage.
