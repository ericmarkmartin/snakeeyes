From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Collections DictWalk DictMerge SequenceStorage DictStorage.
From SnakeEyes.Iris Require Import Ownership Allocation SequenceStorage.

Definition dictionariesΣ (Id : Type) `{Countable Id} : gFunctors :=
  #[sequencesΣ Id; ghost_mapΣ Id (dictionary_entry Id)].

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id),
            !ghost_mapG Σ Id (dictionary_entry Id)}.
  Implicit Types (γ : object_names) (η κ : gname) (w : dictionary_world Id)
    (roots : gmultiset Id) (x key value : Id) (header : sequence_header Id) (xs : cells Id).

  Definition dictionary_store γ η κ w roots : iProp Σ :=
    (sequence_store γ η (sequence_part w) roots ∗
     ghost_map_auth κ 1 (dictionaries w) ∗ ⌜dict_consistent w⌝)%I.

  Definition dictionary_fact γ κ x (q : Qp) header xs : iProp Σ :=
    (object_fact γ x q (dict_record header xs) ∗
      x ↪[κ]{#q} ((header, xs) : dictionary_entry Id))%I.

  Global Instance dictionary_fractional γ κ x header xs :
    Fractional (λ q, dictionary_fact γ κ x q header xs).
  Proof. unfold dictionary_fact. apply _. Qed.

  Global Instance dictionary_as_fractional γ κ x q header xs :
    AsFractional (dictionary_fact γ κ x q header xs)
      (λ p, dictionary_fact γ κ x p header xs) q.
  Proof. split; [done|apply _]. Qed.

  Lemma new_dictionary_store γ η sw roots :
    sequence_store γ η sw roots ==∗ ∃ κ, dictionary_store γ η κ (DictionaryWorld sw ∅) roots.
  Proof.
    iIntros "Hs". iMod (ghost_map_alloc_empty (K := Id) (V := dictionary_entry Id)) as (κ) "Hm".
    iModIntro. iExists κ. rewrite /dictionary_store /=. iFrame.
    iPureIntro. intros x header xs. simpl. by rewrite lookup_empty.
  Qed.

  (* Reuse a sequence update in a world that also contains dictionaries.
     There is only one authoritative object graph and one set of roots. *)
  Lemma sequence_update_frame γ η κ w roots x header phase :
    dictionaries w !! x = None ->
    let updated := put_payload (sequence_part w) x header phase in
    dictionary_store γ η κ w roots -∗
    sequence_store γ η (sequence_part w) roots ∗
    (∀ rs, sequence_store γ η updated rs -∗
      dictionary_store γ η κ (DictionaryWorld updated (dictionaries w)) rs).
  Proof.
    iIntros (Hfresh updated) "($ & Hm & %Hdict)". iIntros (rs) "Hs".
    rewrite /dictionary_store /=. iFrame. iPureIntro. by apply sequence_preserves_dictionaries.
  Qed.

  Lemma dictionary_lookup γ η κ w roots x q header xs :
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x q header xs -∗
    ⌜dictionaries w !! x = Some (header, xs)⌝.
  Proof.
    iIntros "(_ & Hm & _) [_ Hx]". iApply (ghost_map_lookup with "Hm Hx").
  Qed.

  Lemma sequence_separate γ η κ w roots x q header phase :
    dictionary_store γ η κ w roots -∗ payload_fact γ η x q header phase -∗
    ⌜dictionaries w !! x = None⌝.
  Proof.
    iIntros "(Hs & _ & %Hdict) Hpayload".
    iDestruct (payload_lookup with "Hs Hpayload") as %Hrow. iPureIntro.
    destruct (dictionaries w !! x) as [[hdr slots]|] eqn:Hx; last done.
    have Hbad := proj1 (Hdict _ _ _ Hx). rewrite Hbad in Hrow. discriminate.
  Qed.

  Lemma dictionary_not_sequence γ η κ w roots x q header xs p other phase :
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x q header xs -∗
    payload_fact γ η x p other phase -∗ False.
  Proof.
    iIntros "Hs Hd Hpayload".
    iDestruct (sequence_separate with "Hs Hpayload") as %Hnone.
    iDestruct (dictionary_lookup with "Hs Hd") as %Hsome.
    rewrite Hnone in Hsome. discriminate.
  Qed.

  Lemma dictionary_agree γ κ x p q h1 h2 xs ys :
    dictionary_fact γ κ x p h1 xs -∗ dictionary_fact γ κ x q h2 ys -∗
    ⌜h1 = h2 /\ xs = ys⌝.
  Proof.
    iIntros "[_ Ha] [_ Hb]". iDestruct (ghost_map_elem_agree with "Ha Hb") as %[=]. done.
  Qed.

  Lemma dictionary_live γ η κ w roots x q header xs :
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x q header xs -∗
    ⌜items_live (sequence_part w) (cell_refs xs)⌝.
  Proof.
    iIntros "[(_ & Hs & _) _] [Hx _]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iDestruct (object_lookup with "Hs Hx") as %Hx.
    iPureIntro. eapply dictionary_refs_live; eassumption.
  Qed.

  Lemma dictionary_positions γ η κ w roots x q header xs :
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x q header xs -∗
    ⌜stored_cells w x = Some xs /\ stored_entries w x = Some (live_entries xs)⌝.
  Proof.
    iIntros "Hs Hx". iDestruct (dictionary_lookup with "Hs Hx") as %Hx.
    iPureIntro. rewrite /stored_entries /stored_cells Hx. done.
  Qed.

  Lemma walk_snapshot {E} (model : walk_model (dictionary_world Id) Id E)
      γ η κ w roots x q header xs :
    (forall u y, positions model u y = stored_cells u y) ->
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x q header xs -∗
    ⌜positions model w x = Some xs /\
     entries (collections model) w x = Some (live_entries xs)⌝.
  Proof.
    iIntros (Hpositions) "Hs Hd".
    iDestruct (dictionary_positions with "Hs Hd") as %[Hcells _].
    iPureIntro. split; first by rewrite Hpositions.
    apply positions_agree. by rewrite Hpositions.
  Qed.

  Lemma dictionary_root_live γ η κ w roots x :
    dictionary_store γ η κ w roots -∗ root γ x -∗
    ⌜live (sequence_heap (sequence_part w)) x⌝.
  Proof. iIntros "[Hs _] Hx". iApply (sequence_root_live with "Hs Hx"). Qed.

  Lemma dictionary_aliases γ η κ w roots x :
    dictionary_store γ η κ w roots -∗ root γ x -∗ root γ x -∗ ⌜2 ≤ multiplicity x roots⌝.
  Proof. iIntros "[[_ [Hs _]] _] H1 H2". iApply (aliases_count with "Hs H1 H2"). Qed.

  Lemma acquire_dictionary_root γ η κ w roots x :
    live (sequence_heap (sequence_part w)) x ->
    dictionary_store γ η κ w roots ==∗ dictionary_store γ η κ w (roots ⊎ {[+ x +]}) ∗ root γ x.
  Proof.
    iIntros (Hx) "[Hs Hrest]".
    iMod (root_from_sequence _ _ _ _ x Hx with "Hs") as "[Hs $]".
    iModIntro. rewrite /dictionary_store. by iFrame.
  Qed.

  Lemma release_dictionary_root γ η κ w roots x :
    dictionary_store γ η κ w roots -∗ root γ x ==∗ dictionary_store γ η κ w (roots ∖ {[+ x +]}).
  Proof.
    iIntros "[Hs Hrest] Hx". iMod (release_sequence_root with "Hs Hx") as "Hs".
    iModIntro. rewrite /dictionary_store. by iFrame.
  Qed.

  Lemma allocate_dictionary γ η κ w roots x c :
    sequence_heap (sequence_part w) !! x = None ->
    is_class (sequence_heap (sequence_part w)) c ->
    let header := SequenceHeader c ∅ [] in
    let after := put_dictionary w x header [] in
    dictionary_store γ η κ w roots ==∗
    dictionary_store γ η κ after (roots ⊎ {[+ x +]}) ∗ dictionary_fact γ κ x 1 header [] ∗
    root γ x ∗ ⌜stored_entries after x = Some []⌝.
  Proof.
    iIntros (Hfresh Hclass header after) "((%Hseq & Hs & Hseqs) & Hm & %Hdict)".
    have Hfree : payloads (sequence_part w) !! x = None.
    { destruct (payloads (sequence_part w) !! x) as [[hdr phase]|] eqn:Hx; last done.
      have Hobj := Hseq _ _ _ Hx. rewrite /object_at Hfresh in Hobj. discriminate. }
    have Habsent : dictionaries w !! x = None.
    { destruct (dictionaries w !! x) as [[hdr xs]|] eqn:Hx; last done.
      have Hobj := proj2 (Hdict _ _ _ Hx). rewrite /object_at Hfresh in Hobj. discriminate. }
    iMod (ghost_map_insert x (header, []) with "Hm") as "[Hm Hd]"; first done.
    iMod (allocate_initialized _ _ _ x c Ordinary Hfresh Hclass I with "Hs") as "[Hs Hx]".
    iMod (root_acquire _ _ _ x with "Hs") as "[Hs Hr]".
    { exists (initial_record c Ordinary). by rewrite /object_at lookup_insert_eq. }
    iModIntro. iSplitL "Hs Hseqs Hm".
    - rewrite /dictionary_store /sequence_store. iFrame. iPureIntro.
      split; [by apply update_preserves_sequences|by apply update_dict_consistent].
    - rewrite /dictionary_fact. iFrame. iPureIntro. exact (updated_entries w x header []).
  Qed.

  Local Lemma update_cells γ η κ w roots x header before xs :
    items_live (sequence_part w) (cell_refs xs) ->
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x 1 header before ==∗
    dictionary_store γ η κ (put_dictionary w x header xs) roots ∗
    dictionary_fact γ κ x 1 header xs.
  Proof.
    iIntros (Hitems) "((%Hseq & Hs & Hseqs) & Hm & %Hdict) [Hx Hd]".
    iDestruct (ghost_map_lookup with "Hm Hd") as %Hrow.
    destruct (Hdict _ _ _ Hrow) as [Hfree Hx].
    iDestruct "Hs" as "(%Hclosed & %Hroots & Hmap & Hauth)".
    iMod (ghost_map_update (header, xs) with "Hm Hd") as "[Hm Hd]".
    iMod (ghost_map_update (Some (dict_record header xs)) with "Hmap Hx") as "[Hmap Hx]".
    iModIntro. rewrite /dictionary_store /sequence_store /object_store /dictionary_fact
      /object_fact /=. iFrame.
    iPureIntro. split; last by apply update_dict_consistent.
    split; first by apply update_preserves_sequences. split.
    - exact (update_dictionary_closed _ _ _ _ _ Hclosed Hx Hitems).
    - intros y Hy. by apply live_insert, Hroots.
  Qed.

  (* Each result borrows the actual resident key and value. Neither
     advancing a cursor nor seeing the same handle creates a new root. *)
  Definition cursor_borrow γ κ x q i j key value : iProp Σ :=
    (∃ header xs, dictionary_fact γ κ x q header xs ∗
       ⌜dict_next xs i = Some (j, (key, value))⌝)%I.

  Lemma borrow_next γ κ x q header xs i j key value :
    dict_next xs i = Some (j, (key, value)) ->
    dictionary_fact γ κ x q header xs -∗
    dictionary_fact γ κ x (q/2) header xs ∗ cursor_borrow γ κ x (q/2) i j key value.
  Proof.
    iIntros (Hnext) "Hd".
    iEval (rewrite (fractional_half _ _ _ (dictionary_as_fractional γ κ x q header xs))) in "Hd".
    iDestruct "Hd" as "[$ Hborrow]". iExists header, xs. by iFrame.
  Qed.

  Lemma return_cursor γ κ x p q header xs i j key value :
    dictionary_fact γ κ x p header xs -∗ cursor_borrow γ κ x q i j key value -∗
    dictionary_fact γ κ x (p + q) header xs ∗ ⌜dict_next xs i = Some (j, (key, value))⌝.
  Proof.
    iIntros "Hd Hborrow". iDestruct "Hborrow" as (hdr ys) "[Hother %Hnext]".
    iDestruct (dictionary_agree with "Hd Hother") as %[Hhdr Hcells]. subst hdr ys.
    iCombine "Hd Hother" as "Hboth". by iFrame.
  Qed.

  Lemma cursor_prevents_write γ κ x header xs q i j key value :
    dictionary_fact γ κ x 1 header xs -∗ cursor_borrow γ κ x q i j key value -∗ False.
  Proof.
    iIntros "[_ Hfull] Hborrow". iDestruct "Hborrow" as (hdr ys) "[[_ Hpart] _]".
    iDestruct (ghost_map_elem_ne with "Hfull Hpart") as %Hne. done.
  Qed.

  Lemma promote_cursor γ η κ w roots x q i j key value :
    dictionary_store γ η κ w roots -∗ cursor_borrow γ κ x q i j key value ==∗
    dictionary_store γ η κ w (roots ⊎ {[+ key +]} ⊎ {[+ value +]}) ∗
    cursor_borrow γ κ x q i j key value ∗ root γ key ∗ root γ value.
  Proof.
    iIntros "Hs Hborrow". iDestruct "Hborrow" as (header xs) "[Hd %Hnext]".
    iDestruct (dictionary_live with "Hs Hd") as %Hlive.
    destruct (pair_in_refs _ _ _ (next_cell_member _ _ _ _ _ Hnext)) as [Hkey Hvalue].
    iMod (acquire_dictionary_root _ _ _ _ _ key (Hlive _ Hkey) with "Hs") as "[Hs $]".
    iMod (acquire_dictionary_root _ _ _ _ _ value (Hlive _ Hvalue) with "Hs") as "[$ $]".
    iModIntro. iExists header, xs. by iFrame.
  Qed.

  Variable equal : Id -> Id -> bool.

  (* Writes borrow both inputs. Their liveness can come from a single
     root if they alias. On replacement only the old value needs release,
     since the key keeps its original identity and position. *)
  Lemma put_dictionary_item γ η κ w roots x header xs replace key value :
    live (sequence_heap (sequence_part w)) key -> live (sequence_heap (sequence_part w)) value ->
    let updated := put_cells equal replace key value xs in
    let mid := put_dictionary w x header updated in
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x 1 header xs ==∗
    ∃ rs, dictionary_store γ η κ mid rs ∗ dictionary_fact γ κ x 1 header updated ∗
      previous_root γ (displaced equal replace key xs) ∗
      ⌜stored_entries mid x = Some (put equal replace key value (live_entries xs))⌝.
  Proof.
    iIntros (Hkey Hvalue updated mid) "Hs Hd".
    iDestruct (dictionary_live with "Hs Hd") as %Hlive.
    iAssert (|==> ∃ rs, dictionary_store γ η κ w rs ∗ previous_root γ (displaced equal replace key xs))%I
      with "[Hs]" as "Hsaved".
    { destruct (displaced equal replace key xs) as [old|] eqn:Hold.
      - have Href := displaced_in_refs _ _ _ _ _ Hold.
        iMod (acquire_dictionary_root _ _ _ _ _ old (Hlive _ Href) with "Hs") as "[Hs Hold]".
        iModIntro. iExists _. by iFrame.
      - iModIntro. iExists roots. by iFrame. }
    iMod "Hsaved" as (rs) "[Hs Hold]".
    iMod (update_cells _ _ _ _ _ _ _ _ updated with "Hs Hd") as "[Hs Hd]".
    { intros y Hy. apply put_refs in Hy as [->|[->|Hy]]; auto. }
    iModIntro. iExists rs. iFrame. iPureIntro.
    rewrite /mid updated_entries /updated. by rewrite put_projection.
  Qed.

  (* Removing by an equal search key releases the resident key, which
     need not be identical to the search key. Leave a hole for cursors. *)
  Lemma delete_dictionary_item γ η κ w roots x header xs key resident old :
    find_cell equal key xs = Some (resident, old) ->
    let updated := remove_cell equal key xs in
    let mid := put_dictionary w x header updated in
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x 1 header xs ==∗
    dictionary_store γ η κ mid (roots ⊎ {[+ resident +]} ⊎ {[+ old +]}) ∗
    dictionary_fact γ κ x 1 header updated ∗ root γ resident ∗ root γ old.
  Proof.
    iIntros (Hfind updated mid) "Hs Hd".
    iDestruct (dictionary_live with "Hs Hd") as %Hlive.
    destruct (pair_in_refs _ _ _ (proj2 (found_resident _ _ _ _ _ Hfind))) as [Hk Hv].
    iMod (acquire_dictionary_root _ _ _ _ _ resident (Hlive _ Hk) with "Hs") as "[Hs $]".
    iMod (acquire_dictionary_root _ _ _ _ _ old (Hlive _ Hv) with "Hs") as "[Hs $]".
    iApply (update_cells with "Hs Hd"). intros y Hy. apply Hlive. by apply remove_refs in Hy.
  Qed.

  Lemma capture_references γ η κ w roots (values : list Id) :
    items_live (sequence_part w) values -> dictionary_store γ η κ w roots ==∗
    ∃ rs, dictionary_store γ η κ w rs ∗ ([∗ list] y ∈ values, root γ y).
  Proof.
    revert roots. induction values as [|y tail IH]; intros roots; iIntros (Hlive) "Hs".
    - iModIntro. iExists roots. by iFrame.
    - iMod (acquire_dictionary_root _ _ _ _ _ y with "Hs") as "[Hs Hy]".
      { apply Hlive. by left. }
      iMod (IH with "Hs") as (rs) "[Hs Hrest]".
      { intros z Hz. apply Hlive. by right. }
      iModIntro. iExists rs. by iFrame.
  Qed.

  Lemma detach_dictionary γ η κ w roots x header xs :
    let empty := put_dictionary w x header [] in
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x 1 header xs ==∗
    ∃ rs, dictionary_store γ η κ empty rs ∗ dictionary_fact γ κ x 1 header [] ∗
      ([∗ list] y ∈ cell_refs xs, root γ y) ∗ ⌜stored_entries empty x = Some []⌝.
  Proof.
    iIntros (empty) "Hs Hd". iDestruct (dictionary_live with "Hs Hd") as %Hlive.
    iMod (capture_references _ _ _ _ _ _ Hlive with "Hs") as (rs) "[Hs Hrefs]".
    iMod (update_cells _ _ _ _ _ _ _ _ [] with "Hs Hd") as "[Hs Hd]".
    { intros y Hy. by inversion Hy. }
    iModIntro. iExists rs. iFrame. iPureIntro. exact (updated_entries w x header []).
  Qed.

  (* Clearing transfers the detached roots to the release callback. The
     callback sees an empty dictionary and can insert new entries again. *)
  Lemma clear_with_release {E} (model : collection_model (dictionary_world Id) Id E)
      γ η κ w roots x header xs (post : dictionary_world Id -> iProp Σ) :
    (forall u y, entries model u y = stored_entries u y) ->
    let empty := put_dictionary w x header [] in
    detach model x w empty ->
    dictionary_store γ η κ w roots -∗ dictionary_fact γ κ x 1 header xs -∗
    (∀ rs, dictionary_store γ η κ empty rs -∗ dictionary_fact γ κ x 1 header [] -∗
       ([∗ list] y ∈ cell_refs xs, root γ y) ==∗
       ∃ after rs', dictionary_store γ η κ after rs' ∗ post after ∗
         ⌜drop_entries model x empty after⌝) ==∗
    ∃ after rs, dictionary_store γ η κ after rs ∗ post after ∗ ⌜clear_dict model x w after⌝.
  Proof.
    iIntros (Hentries empty Hdetach) "Hs Hd Hrelease".
    iMod (detach_dictionary with "Hs Hd") as (rs) "(Hs & Hd & Hrefs & %Hempty)".
    iMod ("Hrelease" with "Hs Hd Hrefs") as (after final) "(Hs & Hpost & %Hdrop)".
    iModIntro. iExists after, final. iFrame. iPureIntro.
    exists empty. rewrite Hentries. done.
  Qed.

End Storage.

Module Sparse.
  (* For this example, keys compare equal by parity. Object 3 can find
     resident 1, but it never takes the resident key's place. *)
  Definition key_equal (a b : nat) := Nat.eqb (a mod 2) (b mod 2).

  Example promote_aliases_then_delete
      `{!objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat),
         !ghost_mapG Σ nat (dictionary_entry nat)} :
    ⊢ |==> ∃ γ η κ (w : dictionary_world nat) roots,
      dictionary_store γ η κ w roots ∗
      dictionary_fact γ κ 2 1 (SequenceHeader 0 ∅ []) [None; None] ∗
      root γ 2 ∗ root γ 1 ∗ root γ 1 ∗
      ⌜2 ≤ multiplicity 1 roots /\ live (sequence_heap (sequence_part w)) 1 /\
       stored_entries w 2 = Some []⌝.
  Proof.
    iMod (new_interpreter_class 0) as (γ) "[Hs Hclass]".
    iDestruct (initial_class_fact with "Hs Hclass") as %Hclass.
    iMod (allocate_initialized _ _ _ 1 0 Ordinary with "Hs") as "[Hs Hitem]"; [done|done|done|].
    iDestruct (initial_class_fact with "Hs Hclass") as %Hclass'.
    iMod (allocate_initialized _ _ _ 3 0 Ordinary with "Hs") as "[Hs Hsearch]"; [done|done|done|].
    iDestruct (initial_class_fact with "Hs Hclass") as %Hclass''.
    iMod (new_sequence_store with "Hs") as (η) "Hs".
    iMod (new_dictionary_store with "Hs") as (κ) "Hs".
    iMod (allocate_dictionary _ _ _ _ _ 2 0 with "Hs") as "(Hs & Hd & Hdict & _)"; [done|done|].
    (* Insert and delete once to leave a hole at cursor position zero. *)
    iAssert ⌜live _ 1⌝%I as %Hlive.
    { iDestruct "Hs" as "[[_ [Hs _]] _]".
      iDestruct (object_lookup with "Hs Hitem") as %Hitem. iPureIntro. by eexists. }
    iMod (put_dictionary_item key_equal _ _ _ _ _ 2 _ [] true 1 1 Hlive Hlive with "Hs Hd")
      as (rs) "(Hs & Hd & _)".
    iMod (delete_dictionary_item key_equal _ _ _ _ _ 2 _ [Some (1,1)] 3 1 1 eq_refl
      with "Hs Hd") as "(Hs & Hd & Hkey & Hvalue)".
    iDestruct (dictionary_root_live with "Hs Hkey") as %Hlive'.
    iMod (put_dictionary_item key_equal _ _ _ _ _ 2 _ [None] true 1 1 Hlive' Hlive' with "Hs Hd")
      as (more) "(Hs & Hd & _)".
    iMod (release_dictionary_root with "Hs Hkey") as "Hs".
    iMod (release_dictionary_root with "Hs Hvalue") as "Hs".
    (* The cursor skips the hole. Promote the key and value, return
       their structural borrow and delete using the equal search key. *)
    iDestruct (borrow_next _ _ _ _ _ [None; Some (1,1)] 0%Z 2%Z 1 1 eq_refl
      with "Hd") as "[Hd Hb]".
    iMod (promote_cursor with "Hs Hb") as "(Hs & Hb & Hkey & Hvalue)".
    iDestruct (return_cursor with "Hd Hb") as "[Hd _]". iEval (rewrite Qp.div_2) in "Hd".
    iMod (delete_dictionary_item key_equal _ _ _ _ _ 2 _ [None; Some (1,1)] 3 1 1 eq_refl
      with "Hs Hd") as "(Hs & Hd & Hresident & Hold)".
    iMod (release_dictionary_root with "Hs Hresident") as "Hs".
    iMod (release_dictionary_root with "Hs Hold") as "Hs".
    iDestruct (dictionary_root_live with "Hs Hkey") as %Hstill.
    iDestruct (dictionary_positions with "Hs Hd") as %[_ Hempty].
    iDestruct (dictionary_aliases with "Hs Hkey Hvalue") as %Haliases.
    iModIntro. iExists γ, η, κ, _, _. by iFrame.
  Qed.
End Sparse.
