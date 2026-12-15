From Stdlib Require Import ZArith.
From iris.base_logic.lib Require Import ghost_map.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects SequenceStorage DictStorage SetStorage.
From SnakeEyes.Iris Require Import Ownership Allocation SequenceStorage DictStorage.

Definition setsΣ (Id : Type) `{Countable Id} : gFunctors :=
  #[dictionariesΣ Id; ghost_mapΣ Id (set_entry Id)].

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id), !ghost_mapG Σ Id (set_entry Id)}.
  Implicit Types (γ : object_names) (η κ ζ : gname) (w : set_world Id) (rs : gmultiset Id)
    (x key : Id) (header : sequence_header Id) (payload : set_payload Id).
  Local Notation seq w := (sequence_part (mapping w)).
  Local Notation heap w := (sequence_heap (seq w)).

  Definition set_store γ η κ ζ w rs : iProp Σ :=
    (dictionary_store γ η κ (mapping w) rs ∗
      ghost_map_auth ζ 1 (sets w) ∗ ⌜set_consistent w⌝)%I.

  Definition set_fact γ ζ x (q : Qp) header payload : iProp Σ :=
    (object_fact γ x q (set_record header payload) ∗
      x ↪[ζ]{#q} ((header,payload) : set_entry Id))%I.

  Global Instance set_fractional γ ζ x header payload :
    Fractional (λ q, set_fact γ ζ x q header payload).
  Proof. unfold set_fact. apply _. Qed.

  Global Instance set_as_fractional γ ζ x q header payload :
    AsFractional (set_fact γ ζ x q header payload)
      (λ p, set_fact γ ζ x p header payload) q.
  Proof. split; [done|apply _]. Qed.

  Lemma new_set_store γ η κ dw rs :
    dictionary_store γ η κ dw rs ==∗ ∃ ζ, set_store γ η κ ζ (SetWorld dw ∅) rs.
  Proof.
    iIntros "Hs". iMod (ghost_map_alloc_empty (K := Id) (V := set_entry Id)) as (ζ) "Hm".
    iModIntro. iExists ζ. rewrite /set_store /=. iFrame.
    iPureIntro. intros x header payload. simpl. by rewrite lookup_empty.
  Qed.

  Lemma set_lookup γ η κ ζ w rs x q header payload :
    set_store γ η κ ζ w rs -∗ set_fact γ ζ x q header payload -∗
    ⌜sets w !! x = Some (header,payload)⌝.
  Proof.
    iIntros "(_ & Hsets & _) [_ Hx]". iApply (ghost_map_lookup with "Hsets Hx").
  Qed.

  Lemma set_agree γ ζ x q p h1 h2 a b :
    set_fact γ ζ x q h1 a -∗ set_fact γ ζ x p h2 b -∗ ⌜h1 = h2 /\ a = b⌝.
  Proof. iIntros "[_ H1] [_ H2]". iDestruct (ghost_map_elem_agree with "H1 H2") as %[=]. done. Qed.

  Lemma separate_payloads γ η κ ζ w rs x q header payload :
    set_store γ η κ ζ w rs -∗ set_fact γ ζ x q header payload -∗
    ⌜payloads (seq w) !! x = None /\ dictionaries (mapping w) !! x = None⌝.
  Proof.
    iIntros "Hs Hx". iDestruct (set_lookup with "Hs Hx") as %Hset.
    iDestruct "Hs" as "(_ & _ & %Hconsistent)". iPureIntro.
    by destruct (Hconsistent _ _ _ Hset) as [Hseq [Hdict _]].
  Qed.

  Lemma keys_live γ η κ ζ w rs x q header payload :
    set_store γ η κ ζ w rs -∗ set_fact γ ζ x q header payload -∗
    ⌜items_live (seq w) (values payload)⌝.
  Proof.
    iIntros "[[[_ [Hs _]] _] _] [Hx _]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iDestruct (object_lookup with "Hs Hx") as %Hlookup.
    iPureIntro. exact (set_keys_live w x header payload Hclosed Hlookup).
  Qed.

  (* Ordinary sequence and dictionary updates can reuse the same
     graph and root authority. The set map stays framed. *)
  Lemma frame_dictionary γ η κ ζ w rs x header xs :
    sets w !! x = None ->
    let updated := put_dictionary (mapping w) x header xs in
    set_store γ η κ ζ w rs -∗ dictionary_store γ η κ (mapping w) rs ∗
    (∀ later, dictionary_store γ η κ updated later -∗
      set_store γ η κ ζ (SetWorld updated (sets w)) later).
  Proof.
    iIntros (Hfree updated) "($ & Hm & %Hsets)". iIntros (later) "Hs".
    rewrite /set_store /=. iFrame. iPureIntro. by apply dictionary_preserves_sets.
  Qed.

  Lemma frame_sequence γ η κ ζ w rs x header phase :
    sets w !! x = None -> dictionaries (mapping w) !! x = None ->
    let updated := put_payload (seq w) x header phase in
    set_store γ η κ ζ w rs -∗ sequence_store γ η (seq w) rs ∗
    (∀ later, sequence_store γ η updated later -∗
      set_store γ η κ ζ (SetWorld (DictionaryWorld updated (dictionaries (mapping w))) (sets w)) later).
  Proof.
    iIntros (Hfree Hdict updated) "(Hs & Hm & %Hsets)".
    iDestruct (sequence_update_frame _ _ _ _ _ _ header phase Hdict with "Hs") as "[$ Hclose]".
    iIntros (later) "Hs". iSpecialize ("Hclose" $! later with "Hs").
    rewrite /set_store /=. iFrame. iPureIntro. by apply sequence_preserves_sets.
  Qed.

  Lemma set_root_live γ η κ ζ w rs x :
    set_store γ η κ ζ w rs -∗ root γ x -∗ ⌜live (heap w) x⌝.
  Proof. iIntros "[Hs _] Hx". by iApply (dictionary_root_live with "Hs Hx"). Qed.

  Lemma acquire_root γ η κ ζ w rs x :
    live (heap w) x ->
    set_store γ η κ ζ w rs ==∗ set_store γ η κ ζ w (rs ⊎ {[+ x +]}) ∗ root γ x.
  Proof.
    iIntros (Hx) "[Hs Hrest]".
    iMod (acquire_dictionary_root _ _ _ _ _ x Hx with "Hs") as "[Hs $]".
    iModIntro. rewrite /set_store. by iFrame.
  Qed.

  Lemma release_root γ η κ ζ w rs x :
    set_store γ η κ ζ w rs -∗ root γ x ==∗ set_store γ η κ ζ w (rs ∖ {[+ x +]}).
  Proof.
    iIntros "[Hs Hrest] Hx".
    iMod (release_dictionary_root with "Hs Hx") as "Hs". iModIntro. rewrite /set_store. by iFrame.
  Qed.

  Lemma allocate_set γ η κ ζ w rs x c :
    heap w !! x = None -> is_class (heap w) c ->
    let header := SequenceHeader c ∅ [] in
    let after := put_set w x header fresh_set in
    set_store γ η κ ζ w rs ==∗
    set_store γ η κ ζ after (rs ⊎ {[+ x +]}) ∗ set_fact γ ζ x 1 header fresh_set ∗
      root γ x ∗ ⌜stored_keys after x = Some []⌝.
  Proof.
    iIntros (Hfresh Hclass header after)
      "(((%Hseq & Hs & Hseqs) & Hm & %Hdict) & Hmap & %Hsets)".
    have Hfree : payloads (seq w) !! x = None.
    { destruct (payloads (seq w) !! x) as [[hdr phase]|] eqn:Hx; last done.
      have Hobj := Hseq _ _ _ Hx. rewrite /object_at Hfresh in Hobj. discriminate. }
    have Habsent : dictionaries (mapping w) !! x = None.
    { destruct (dictionaries (mapping w) !! x) as [[hdr xs]|] eqn:Hx; last done.
      have Hobj := proj2 (Hdict _ _ _ Hx). rewrite /object_at Hfresh in Hobj. discriminate. }
    have Hunused : sets w !! x = None.
    { destruct (sets w !! x) as [[hdr p]|] eqn:Hx; last done.
      have Hobj := proj2 (proj2 (Hsets _ _ _ Hx)). rewrite /object_at Hfresh in Hobj. discriminate. }
    iMod (ghost_map_insert x (header,fresh_set) with "Hmap") as "[Hmap Hentry]"; first done.
    iMod (allocate_initialized _ _ _ x c Ordinary Hfresh Hclass I with "Hs") as "[Hs Hx]".
    iMod (root_acquire _ _ _ x with "Hs") as "[Hs Hr]".
    { exists (initial_record c Ordinary). by rewrite /object_at lookup_insert_eq. }
    iModIntro. iSplitL "Hs Hseqs Hm Hmap".
    - rewrite /set_store /dictionary_store /sequence_store. iFrame. iPureIntro.
      split; last by apply update_set_consistent.
      split; [by apply update_preserves_sequences|by apply update_preserves_dictionaries].
    - rewrite /set_fact. iFrame. iPureIntro. exact (updated_keys w x header fresh_set).
  Qed.

  Lemma update_set γ η κ ζ w rs x header before payload :
    items_live (seq w) (values payload) ->
    set_store γ η κ ζ w rs -∗ set_fact γ ζ x 1 header before ==∗
    set_store γ η κ ζ (put_set w x header payload) rs ∗ set_fact γ ζ x 1 header payload.
  Proof.
    iIntros (Hitems) "(((%Hseq & Hs & Hseqs) & Hm & %Hdict) & Hsets & %Hvalid) [Hx Hentry]".
    iDestruct (ghost_map_lookup with "Hsets Hentry") as %Hrow.
    destruct (Hvalid _ _ _ Hrow) as [Hfree [Habsent Hx]].
    iDestruct "Hs" as "(%Hclosed & %Hroots & Hmap & Hauth)".
    iMod (ghost_map_update (header,payload) with "Hsets Hentry") as "[Hsets Hentry]".
    iMod (ghost_map_update (Some (set_record header payload)) with "Hmap Hx") as "[Hmap Hx]".
    iModIntro. rewrite /set_store /dictionary_store /sequence_store /object_store /set_fact
      /object_fact /=. iFrame.
    iPureIntro. split; last by apply update_set_consistent.
    split; last by apply update_preserves_dictionaries.
    split; first by apply update_preserves_sequences. split.
    - exact (update_set_closed w x header before payload Hclosed Hx Hitems).
    - intros y Hy. by apply live_insert, Hroots.
  Qed.
End Storage.
