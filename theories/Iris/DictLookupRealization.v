From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Number SequenceStorage DictStorage.
From SnakeEyes.Iris Require Import Contract Effects Loan Ownership Publication GraphHandles
  Realization RealizeEffects RealizePublication HashProbe DictionaryProbe DictionaryState
  DictStorageRead DictStorageLookup DictStorageReference.

Section General.
  Context {Σ : gFunctors} {O E : Type} {maximum : Z}.
  Local Notation hash := (hash_value maximum).

  Lemma realize_lookup (compute : binding Σ O (api_result hash E))
      (find : binding Σ (O * O * hash) (api_result (option (O * O)) E)) :
    realizable compute -> realizable find -> realizable (lookup_binding compute find).
  Proof.
    iIntros (Hhash Hfind [x key] Φ) "H".
    iMod (Hhash key _ with "H") as ([h|e]) "H"; last by iExists (Raised e).
    by iApply (Hfind (x,key,h)).
  Qed.

  Lemma realize_value (read : binding Σ (O * O) (api_result (option O) E))
      (keep : binding Σ O unit) :
    realizable read -> realizable keep -> realizable (acquire_binding read keep).
  Proof.
    iIntros (Hread Hkeep a Φ) "H". iMod (Hread a _ with "H") as ([[v|]|e]) "H".
    - iMod (Hkeep v _ with "H") as (_) "H". by iExists (Returned (Some v)).
    - by iExists (Returned None).
    - by iExists (Raised e).
  Qed.
End General.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id)}.
  Variable γ : object_names.
  Variable η κ : gname.
  Context {maximum : Z}.
  Variable common : hash_value maximum.

  Lemma realize_row : realizable (row γ η κ common (Id := Id) (Σ := Σ)).
  Proof. apply realize_lookup; [apply realize_pure|apply realize_read_dictionary]. Qed.

  Lemma realize_contains : realizable (contains γ η κ common (Id := Id) (Σ := Σ)).
  Proof.
    apply realize_loan; first by apply realize_pair; apply realize_identity.
    apply realize_chain; last apply realize_pure.
    apply realize_chain; [apply realize_row|apply realize_pure].
  Qed.

  Lemma realize_read_value : realizable (lookup γ η κ common (Id := Id) (Σ := Σ)).
  Proof. apply realize_chain; [apply realize_row|apply realize_pure]. Qed.

  Lemma realize_borrow : realizable (borrow γ η κ common (Id := Id) (Σ := Σ)).
  Proof.
    apply realize_loan; first by apply realize_pair; apply realize_identity.
    apply realize_publication; [apply realize_read_value|apply realize_optional, realize_logical].
  Qed.

  Lemma realize_retain : realizable (retain γ (Id := Id) (Σ := Σ)).
  Proof.
    iIntros (v Φ) "H". iMod (realize_pin γ (Some v) _ with "H") as (_) "H". by iExists tt.
  Qed.

  Lemma realize_reference : realizable (raw_reference γ η κ common (Id := Id) (Σ := Σ)).
  Proof.
    apply realize_loan; first by apply realize_pair; apply realize_identity.
    apply realize_publication.
    - apply realize_value; [apply realize_read_value|apply realize_retain].
    - apply realize_status_publisher, realize_optional, realize_logical.
  Qed.
End Storage.
