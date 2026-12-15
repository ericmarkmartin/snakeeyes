From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage Construction.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Context {Handle E : Type}.
  Variable effects : sequence_effects Id E.
  Variable γ : object_names.
  Variable η : gname.
  Variable representation : Handle -> Id -> iProp Σ.
  Variable rest : sequence_world Id -> gmultiset Id -> option E -> iProp Σ.

  Definition runtime w err :=
    (∃ roots, sequence_store γ η w roots ∗ rest w roots err)%I.

  Definition building family p x slots :=
    (representation p x ∗ ∃ header, builder γ η x header family slots)%I.

  (* Publication in the client contract only exposes a view. The store
     already contains every item, and its indicator and roots are unchanged.
     A runtime can retain the completed payload in its ownership protocol. *)
  Lemma publish_with (owns : Handle -> Id -> iProp Σ) :
    (□ ∀ p x header family items, representation p x -∗ root γ x -∗
      payload_fact γ η x 1 header (PrivateSlots family (Some <$> items)) -∗ owns p x) -∗
    publish (storage_construction effects) runtime owns building.
  Proof.
    iIntros "#Hown !>" (family p x items w err) "[Hp Hb] Hs".
    iDestruct "Hb" as (header) "Hb". iDestruct "Hs" as (roots) "[Hs Hrest]".
    iDestruct (ready_view effects γ η w roots x header family items with "Hs Hb")
      as "($ & Hx & Hd & Hs)".
    iSplitL "Hp Hx Hd"; first by iApply ("Hown" with "Hp Hx Hd").
    iExists roots. by iFrame.
  Qed.

  Lemma publish_root :
    ⊢ publish (storage_construction effects) runtime
      (λ p x, representation p x ∗ root γ x)%I building.
  Proof. iApply publish_with. by iIntros "!>" (p x h k items) "$ $ _". Qed.
End Storage.
