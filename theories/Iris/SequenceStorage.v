From Stdlib Require Import ZArith List.
From iris.base_logic.lib Require Import ghost_map.
From iris.bi.lib Require Import fractional.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Mutation Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership Allocation.

Definition sequencesΣ (Id : Type) `{Countable Id} : gFunctors :=
  #[objectsΣ Id; ghost_mapΣ Id (sequence_entry Id)].

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Implicit Types (γ : object_names) (η : gname) (w : sequence_world Id)
    (roots : gmultiset Id) (x y : Id) (header : sequence_header Id)
    (phase : sequence_phase Id) (family : array_kind) (slots : list (option Id)) (items : list Id).

  (* The payload map and object graph agree at every stored sequence.
     The graph, including all initialized slots, controls liveness. *)
  Definition sequence_store γ η w roots : iProp Σ :=
    (⌜consistent w⌝ ∗ object_store γ (sequence_heap w) roots ∗
      ghost_map_auth η 1 (payloads w))%I.

  Definition payload_fact γ η x (q : Qp) header phase : iProp Σ :=
    (object_fact γ x q (sequence_record header phase) ∗
      x ↪[η]{#q} ((header, phase) : sequence_entry Id))%I.

  Definition builder γ η x header family slots : iProp Σ :=
    (root γ x ∗ payload_fact γ η x 1 header (PrivateSlots family slots))%I.

  Definition published γ η x q header family items : iProp Σ :=
    payload_fact γ η x q header (Published family items).

  Global Instance payload_fractional γ η x header phase :
    Fractional (λ q, payload_fact γ η x q header phase).
  Proof. unfold payload_fact. apply _. Qed.

  Global Instance published_fractional γ η x header family items :
    Fractional (λ q, published γ η x q header family items).
  Proof. apply payload_fractional. Qed.

  Global Instance published_as_fractional γ η x q header family items :
    AsFractional (published γ η x q header family items)
      (λ p, published γ η x p header family items) q.
  Proof. split; [done|apply _]. Qed.

  Lemma new_sequence_store γ (h : object_heap Id) roots :
    object_store γ h roots ==∗ ∃ η, sequence_store γ η (SequenceWorld h ∅) roots.
  Proof.
    iIntros "Hs". iMod (ghost_map_alloc_empty (K := Id) (V := sequence_entry Id)) as (η) "Hm".
    iModIntro. iExists η. rewrite /sequence_store /=. iFrame.
    iPureIntro. intros x header phase. simpl. by rewrite lookup_empty.
  Qed.

  Lemma payload_lookup γ η w roots x q header phase :
    sequence_store γ η w roots -∗ payload_fact γ η x q header phase -∗
    ⌜payloads w !! x = Some (header, phase)⌝.
  Proof.
    iIntros "(_ & _ & Hm) [_ Hx]". iApply (ghost_map_lookup with "Hm Hx").
  Qed.

  Lemma payload_live γ η w roots x q header phase :
    sequence_store γ η w roots -∗ payload_fact γ η x q header phase -∗
    ⌜slots_live w (phase_slots phase)⌝.
  Proof.
    iIntros "(_ & Hs & _) [Hx _]".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iDestruct (object_lookup with "Hs Hx") as %Hx.
    iPureIntro. eapply stored_slots_live; eassumption.
  Qed.

  Lemma published_live γ η w roots x q header family items :
    sequence_store γ η w roots -∗ published γ η x q header family items -∗
    ⌜items_live w items⌝.
  Proof.
    iIntros "Hs Hx". iDestruct (payload_live with "Hs Hx") as %Hlive.
    iPureIntro. by apply full_slots_live.
  Qed.

  Lemma published_agree γ η x p q h1 h2 k1 k2 a b :
    published γ η x p h1 k1 a -∗ published γ η x q h2 k2 b -∗
    ⌜h1 = h2 /\ k1 = k2 /\ a = b⌝.
  Proof.
    iIntros "[_ Ha] [_ Hb]".
    iDestruct (ghost_map_elem_agree with "Ha Hb") as %[=]. done.
  Qed.

  Lemma builder_private γ η x header family slots q other family' items :
    builder γ η x header family slots -∗ published γ η x q other family' items -∗ False.
  Proof.
    iIntros "[_ [_ Ha]] [_ Hb]".
    iDestruct (ghost_map_elem_agree with "Ha Hb") as %[=].
  Qed.

  Lemma root_from_sequence γ η w roots y :
    live (sequence_heap w) y ->
    sequence_store γ η w roots ==∗ sequence_store γ η w (roots ⊎ {[+ y +]}) ∗ root γ y.
  Proof.
    iIntros (Hy) "(Hconsistent & Hs & Hm)".
    iMod (root_acquire _ _ _ y Hy with "Hs") as "[Hs $]".
    iModIntro. rewrite /sequence_store. by iFrame.
  Qed.

  Lemma release_sequence_root γ η w roots y :
    sequence_store γ η w roots -∗ root γ y ==∗
    sequence_store γ η w (roots ∖ {[+ y +]}).
  Proof.
    iIntros "(Hconsistent & Hs & Hm) Hy".
    iMod (root_release with "Hs Hy") as "Hs".
    iModIntro. rewrite /sequence_store. by iFrame.
  Qed.

  Lemma sequence_root_live γ η w roots y :
    sequence_store γ η w roots -∗ root γ y -∗ ⌜live (sequence_heap w) y⌝.
  Proof. iIntros "(_ & Hs & _) Hy". iApply (root_live with "Hs Hy"). Qed.

  (* Only the mutation rules below expose this update. Calling code
     must also discharge its reference transfers and release effects. *)
  Local Lemma update_payload γ η w roots x header before phase :
    sequence_step before phase -> slots_live w (phase_slots phase) ->
    sequence_store γ η w roots -∗ payload_fact γ η x 1 header before ==∗
    sequence_store γ η (put_payload w x header phase) roots ∗ payload_fact γ η x 1 header phase.
  Proof.
    iIntros (_ Hitems) "(%Hconsistent & Hs & Hm) [Hx Hd]".
    iDestruct (object_lookup with "Hs Hx") as %Hx.
    iDestruct "Hs" as "(%Hclosed & %Hroots & Hmap & Hauth)".
    iMod (ghost_map_update (header, phase) with "Hm Hd") as "[Hm Hd]".
    iMod (ghost_map_update (Some (sequence_record header phase)) with "Hmap Hx") as "[Hmap Hx]".
    iModIntro. rewrite /sequence_store /object_store /payload_fact /object_fact /=. iFrame.
    iPureIntro. split; first by apply put_consistent. split.
    - exact (change_payload_closed _ _ _ _ _ Hclosed Hx Hitems).
    - intros y Hy. by apply live_insert, Hroots.
  Qed.

  Definition previous_root γ (old : option Id) : iProp Σ :=
    match old with None => emp%I | Some value => root γ value end.

  Definition exchanged roots y (old : option Id) :=
    let rest := roots ∖ {[+ y +]} in
    match old with None => rest | Some value => rest ⊎ {[+ value +]} end.

  (* The new slot consumes its input reference. The displaced object
     receives a temporary root, even when it aliases the incoming one. *)
  Local Lemma exchange γ η w roots y old :
    (forall value, old = Some value -> live (sequence_heap w) value) ->
    sequence_store γ η w roots -∗ root γ y ==∗
    sequence_store γ η w (exchanged roots y old) ∗ previous_root γ old.
  Proof.
    iIntros (Hlive) "Hs Hy".
    iMod (release_sequence_root with "Hs Hy") as "Hs". destruct old as [value|].
    - iApply (root_from_sequence with "Hs"). by apply Hlive.
    - by iFrame.
  Qed.

  Context {E : Type}.
  Variable effects : sequence_effects Id E.
  Local Notation arrays := (storage_arrays effects).
  Local Notation construction := (storage_construction effects).

  Lemma create_builder γ η w roots x family n :
    (0 <= n)%Z -> sequence_heap w !! x = None ->
    is_class (sequence_heap w) (family_class effects family) ->
    let header := fresh_header effects family in
    let after := put_payload w x header (PrivateSlots family (vacant n)) in
    sequence_store γ η w roots ==∗
    sequence_store γ η after (roots ⊎ {[+ x +]}) ∗ builder γ η x header family (vacant n) ∗
    ⌜create construction family n w (Returned x) after⌝.
  Proof.
    iIntros (Hn Hfresh Hclass header after) "(%Hconsistent & Hs & Hm)".
    have Habsent : payloads w !! x = None.
    { destruct (payloads w !! x) as [[hdr phase]|] eqn:Hx; last done.
      have Hobj := Hconsistent _ _ _ Hx. unfold object_at in Hobj. congruence. }
    set (phase := PrivateSlots family (@vacant Id n)).
    iMod (ghost_map_insert x (header, phase) with "Hm") as "[Hm Hd]"; first done.
    iMod (object_allocate _ _ _ x (sequence_record header phase) Hfresh with "Hs")
      as "[Hs Hx]".
    { apply fresh_record_valid. by apply fresh_class_preserved. }
    iMod (root_acquire _ _ _ x with "Hs") as "[Hs Hr]".
    { exists (sequence_record header phase). by rewrite /object_at lookup_insert_eq. }
    iModIntro. iSplitL "Hs Hm".
    - rewrite /sequence_store. iFrame. iPureIntro. by apply put_consistent.
    - rewrite /builder /payload_fact. iFrame. iPureIntro. apply Created; first done.
      repeat split; done.
  Qed.

  Lemma fill_builder γ η w roots x header family slots n y old :
    at_index slots n = Some old ->
    let written := replace_at slots n (Some y) in
    let mid := put_payload w x header (PrivateSlots family written) in
    sequence_store γ η w roots -∗ builder γ η x header family slots -∗ root γ y ==∗
    sequence_store γ η mid (exchanged roots y old) ∗ builder γ η x header family written ∗
    previous_root γ old ∗
    ⌜forall after, drop_previous construction old mid after ->
       fill construction family x slots n y w written (Returned tt) after⌝.
  Proof.
    iIntros (Hindex written mid) "Hs [Hx Hd] Hy".
    iDestruct (payload_lookup with "Hs Hd") as %Hrow.
    iDestruct (payload_live with "Hs Hd") as %Hslots.
    iDestruct (sequence_root_live with "Hs Hy") as %Hy.
    have Hwritten := updated_slots_live w slots n y Hslots Hy.
    iMod (exchange _ _ _ _ y old with "Hs Hy") as "[Hs $]".
    { intros value ->. apply Hslots. exact (index_member _ _ _ Hindex). }
    iMod (update_payload _ _ _ _ _ _ _ (PrivateSlots family written)
      (WriteSlot _ _ _ _ _ Hindex) Hwritten with "Hs Hd") as "[$ Hd]".
    iModIntro. rewrite /builder. iFrame.
    iPureIntro. exact (install_before_release effects _ _ _ _ _ _ _ _ Hrow Hindex Hwritten).
  Qed.

  Lemma fill_empty_slot γ η w roots x header family slots n y :
    at_index slots n = Some None ->
    let written := replace_at slots n (Some y) in
    let after := put_payload w x header (PrivateSlots family written) in
    sequence_store γ η w roots -∗ builder γ η x header family slots -∗ root γ y ==∗
    sequence_store γ η after (roots ∖ {[+ y +]}) ∗ builder γ η x header family written ∗
    ⌜fill construction family x slots n y w written (Returned tt) after⌝.
  Proof.
    iIntros (Hindex written after) "Hs Hb Hy".
    iMod (fill_builder _ _ _ _ _ _ _ _ _ _ _ Hindex with "Hs Hb Hy") as "($ & $ & _ & %Hfill)".
    iModIntro. iPureIntro. by apply Hfill.
  Qed.

  (* Acquire edges to live objects directly. The caller keeps every
     reference, including when several slots contain the same identity. *)
  Lemma fill_batch γ η w roots x header family items :
    items_live w items ->
    let ready := Some <$> items in
    let after := put_payload w x header (PrivateSlots family ready) in
    sequence_store γ η w roots -∗
    builder γ η x header family (vacant (Z.of_nat (length items))) ==∗
    sequence_store γ η after roots ∗ builder γ η x header family ready ∗
    ⌜install construction family x ready w after⌝.
  Proof.
    iIntros (Hitems ready after) "Hs [Hx Hd]".
    iDestruct (payload_lookup with "Hs Hd") as %Hrow.
    have Hlive : slots_live w ready by apply full_slots_live.
    iMod (update_payload _ _ _ _ _ _ _ (PrivateSlots family ready)
      (FillVacant _ _) Hlive with "Hs Hd") as "[$ Hd]".
    iModIntro. iFrame. iPureIntro. eexists _,_. split; first exact Hrow.
    split; last done. by rewrite /ready length_fmap /vacant repeat_length Nat2Z.id.
  Qed.

  (* A complete private builder already has the public contents. The
     caller can recover the root without changing the runtime world. *)
  Lemma ready_view γ η w roots x header family items :
    sequence_store γ η w roots -∗ builder γ η x header family (Some <$> items) -∗
    ⌜contents arrays family w x = Some items⌝ ∗ root γ x ∗
    payload_fact γ η x 1 header (PrivateSlots family (Some <$> items)) ∗
    sequence_store γ η w roots.
  Proof.
    iIntros "Hs [Hx Hd]". iDestruct (payload_lookup with "Hs Hd") as %Hrow.
    iFrame. iPureIntro. by eapply ready_contents.
  Qed.

  Lemma publish_builder γ η w roots x header family items :
    let after := put_payload w x header (Published family items) in
    sequence_store γ η w roots -∗ builder γ η x header family (Some <$> items) ==∗
    sequence_store γ η after roots ∗ published γ η x 1 header family items ∗ root γ x ∗
    ⌜sequence_heap after = sequence_heap w /\ contents arrays family after x = Some items⌝.
  Proof.
    iIntros (after) "Hs [Hx Hd]".
    iDestruct (payload_lookup with "Hs Hd") as %Hrow.
    iDestruct (payload_live with "Hs Hd") as %Hlive.
    iAssert ⌜consistent w⌝%I as %Hconsistent. { iDestruct "Hs" as "[%Hc _]". done. }
    iMod (update_payload _ _ _ _ _ _ _ _ (Publish family items) Hlive with "Hs Hd") as "[$ $]".
    iModIntro. iFrame. iPureIntro. split; first by apply publish_same_heap.
    eapply public_contents. simpl. by rewrite lookup_insert_eq.
  Qed.


  (* A structural borrow owns part of the sequence's current shape.
     Unlike a root, that fraction must be returned before mutation. *)
  Definition structural_borrow γ η x q family n y : iProp Σ :=
    (∃ header items, published γ η x q header family items ∗ ⌜at_index items n = Some y⌝)%I.

  Lemma borrow_index γ η x q header family items n y :
    at_index items n = Some y ->
    published γ η x q header family items -∗
    published γ η x (q/2) header family items ∗ structural_borrow γ η x (q/2) family n y.
  Proof.
    iIntros (Hindex) "Hpub".
    iEval (rewrite (fractional_half _ _ _ (published_as_fractional γ η x q header family items)))
      in "Hpub". iDestruct "Hpub" as "[$ Hborrow]".
    iExists header, items. by iFrame.
  Qed.

  Lemma return_borrow γ η x p q header family items n y :
    published γ η x p header family items -∗ structural_borrow γ η x q family n y -∗
    published γ η x (p + q) header family items ∗ ⌜at_index items n = Some y⌝.
  Proof.
    iIntros "Hpub Hborrow". iDestruct "Hborrow" as (hdr values) "[Hother %Hindex]".
    iDestruct (published_agree with "Hpub Hother") as %[Hhdr [_ Hvalues]]. subst hdr values.
    iCombine "Hpub Hother" as "Hboth". by iFrame.
  Qed.

  Lemma borrow_prevents_write γ η x header family items q n y :
    published γ η x 1 header family items -∗
    structural_borrow γ η x q family n y -∗ False.
  Proof.
    iIntros "[_ Hfull] Hborrow". iDestruct "Hborrow" as (hdr values) "[[_ Hpart] _]".
    iDestruct (ghost_map_elem_ne with "Hfull Hpart") as %Hne. done.
  Qed.

  Lemma borrow_valid γ η w roots x q family n y :
    sequence_store γ η w roots -∗ structural_borrow γ η x q family n y -∗
    ⌜live (sequence_heap w) y /\ exists items, contents arrays family w x = Some items /\
       at_index items n = Some y /\ array_read arrays items w n (Returned y) w⌝.
  Proof.
    iIntros "Hs Hborrow". iDestruct "Hborrow" as (header items) "[Hpub %Hindex]".
    iDestruct (published_live with "Hs Hpub") as %Hlive.
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow.
    iPureIntro. split; first by apply Hlive; eapply index_member.
    exists items. split; first by eapply public_contents.
    split; first done. by apply ReadHit.
  Qed.

  Lemma promote_borrow γ η w roots x q family n y :
    sequence_store γ η w roots -∗ structural_borrow γ η x q family n y ==∗
    sequence_store γ η w (roots ⊎ {[+ y +]}) ∗
    structural_borrow γ η x q family n y ∗ root γ y.
  Proof.
    iIntros "Hs Hborrow".
    iDestruct (borrow_valid with "Hs Hborrow") as %[Hy _].
    iFrame "Hborrow". by iApply (root_from_sequence with "Hs").
  Qed.

  Lemma replace_list γ η w roots x header items n old y :
    at_index items n = Some old ->
    let updated := replace_at items n y in
    let mid := put_payload w x header (Published ListPayload updated) in
    sequence_store γ η w roots -∗ published γ η x 1 header ListPayload items -∗
    root γ y ==∗
    sequence_store γ η mid (exchanged roots y (Some old)) ∗
    published γ η x 1 header ListPayload updated ∗ root γ old ∗
    ⌜contents arrays ListPayload mid x = Some updated /\ at_index updated n = Some y /\
       forall after, on_item_release effects old mid after ->
         list_replace arrays x items w n y (Returned tt) after⌝.
  Proof.
    iIntros (Hindex updated mid) "Hs Hpub Hy".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow.
    iDestruct (published_live with "Hs Hpub") as %Hitems.
    iDestruct (sequence_root_live with "Hs Hy") as %Hy.
    have Hlive := replacement_live _ _ n _ Hitems Hy.
    iMod (exchange _ _ _ _ y (Some old) with "Hs Hy") as "[Hs $]".
    { intros value [= <-]. apply Hitems. exact (index_member _ _ _ Hindex). }
    iMod (update_payload _ _ _ _ _ _ _ _ (ModifyList items updated)
      (proj2 (full_slots_live _ _) Hlive) with "Hs Hpub") as "[$ $]".
    iModIntro. iPureIntro. exact (replacement_committed effects _ _ _ _ _ _ _ Hrow Hindex Hlive).
  Qed.

  (* Remove one published edge and keep its object rooted until the
     release call. A self-reference or repeated edge is handled exactly
     like any other occurrence of the retired item. *)
  Lemma remove_list γ η w roots x header pre y post :
    let updated := (pre ++ post)%list in
    let mid := put_payload w x header (Published ListPayload updated) in
    sequence_store γ η w roots -∗
    published γ η x 1 header ListPayload (pre ++ y :: post) ==∗
    sequence_store γ η mid (roots ⊎ {[+ y +]}) ∗
    published γ η x 1 header ListPayload updated ∗ root γ y ∗
    ⌜committed arrays x w updated mid⌝.
  Proof.
    iIntros (updated mid) "Hs Hpub".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow.
    iDestruct (published_live with "Hs Hpub") as %Hitems.
    have Hy : live (sequence_heap w) y.
    { apply Hitems. rewrite elem_of_app elem_of_cons. auto. }
    have Hlive : items_live w updated.
    { intros z Hz. apply Hitems. rewrite elem_of_app elem_of_cons.
      rewrite /updated elem_of_app in Hz. tauto. }
    iMod (root_from_sequence _ _ _ _ _ Hy with "Hs") as "[Hs $]".
    iMod (update_payload _ _ _ _ _ _ _ _ (ModifyList _ updated)
      (proj2 (full_slots_live _ _) Hlive) with "Hs Hpub") as "[$ $]".
    iModIntro. iPureIntro. exact (commit_published effects _ _ _ _ _ Hrow Hlive).
  Qed.

  (* Insert and append preserve the caller's input root. *)
  Lemma insert_list γ η w roots x header items n y :
    let updated := insert_at items n y in
    let after := put_payload w x header (Published ListPayload updated) in
    sequence_store γ η w roots -∗ published γ η x 1 header ListPayload items -∗
    root γ y ==∗
    sequence_store γ η after roots ∗ published γ η x 1 header ListPayload updated ∗
    root γ y ∗ ⌜array_insert arrays x items w n y (Returned tt) after⌝.
  Proof.
    iIntros (updated after) "Hs Hpub Hy".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow.
    iDestruct (published_live with "Hs Hpub") as %Hitems.
    iDestruct (sequence_root_live with "Hs Hy") as %Hy.
    have Hlive := insertion_live _ _ n _ Hitems Hy.
    iMod (update_payload _ _ _ _ _ _ _ _ (ModifyList items updated)
      (proj2 (full_slots_live _ _) Hlive) with "Hs Hpub") as "[$ $]".
    iModIntro. iFrame. iPureIntro. eapply insert_committed; eassumption.
  Qed.

  Lemma append_list γ η w roots x header items y :
    let after := put_payload w x header (Published ListPayload (items ++ [y])) in
    sequence_store γ η w roots -∗ published γ η x 1 header ListPayload items -∗
    root γ y ==∗
    sequence_store γ η after roots ∗ published γ η x 1 header ListPayload (items ++ [y]) ∗
    root γ y ∗ ⌜append_call arrays x items w y (Returned tt) after⌝.
  Proof.
    iIntros (after) "Hs Hpub Hy".
    iPoseProof (insert_list _ _ _ _ _ _ _ (Z.of_nat (length items)) y with "Hs Hpub Hy")
      as "Hinsert". iEval (rewrite insert_at_end) in "Hinsert". done.
  Qed.

  Lemma reverse_list sort_effect γ η w roots x header items :
    let after := put_payload w x header (Published ListPayload (rev items)) in
    sequence_store γ η w roots -∗ published γ η x 1 header ListPayload items ==∗
    sequence_store γ η after roots ∗ published γ η x 1 header ListPayload (rev items) ∗
    ⌜order_call arrays sort_effect ReverseList x items w (Returned tt) after⌝.
  Proof.
    iIntros (after) "Hs Hpub".
    iDestruct (payload_lookup with "Hs Hpub") as %Hrow.
    iDestruct (published_live with "Hs Hpub") as %Hitems.
    have Hlive := reverse_live _ _ Hitems.
    iMod (update_payload _ _ _ _ _ _ _ _ (ModifyList items (rev items))
      (proj2 (full_slots_live _ _) Hlive) with "Hs Hpub") as "[$ $]".
    iModIntro. iPureIntro. eapply reverse_committed; eassumption.
  Qed.


  (* Promotion keeps the old element live even if releasing the displaced
     reference executes arbitrary code. The callback receives the updated
     list, the temporary root and the world at commit. It may return an
     entirely different payload, so only its own postcondition is retained. *)
  Lemma retain_across_replacement γ η w roots x header items n old y
      (post : sequence_world Id -> iProp Σ) :
    at_index items n = Some old ->
    let updated := replace_at items n y in
    let mid := put_payload w x header (Published ListPayload updated) in
    sequence_store γ η w roots -∗ published γ η x 1 header ListPayload items -∗ root γ y -∗
    (∀ rs, sequence_store γ η mid rs -∗ published γ η x 1 header ListPayload updated -∗
       root γ old ==∗ ∃ after rs', sequence_store γ η after rs' ∗ post after ∗
         ⌜on_item_release effects old mid after⌝) ==∗
    ∃ after rs, sequence_store γ η after rs ∗ post after ∗ root γ old ∗
      ⌜array_read arrays items w n (Returned old) w /\
       list_replace arrays x items w n y (Returned tt) after /\
       live (sequence_heap after) old⌝.
  Proof.
    iIntros (Hindex updated mid) "Hs Hpub Hy Hrelease".
    iDestruct (borrow_index _ _ _ _ _ _ _ _ _ Hindex with "Hpub") as "[Hpub Hborrow]".
    iMod (promote_borrow with "Hs Hborrow") as "(Hs & Hborrow & Hkeep)".
    iDestruct (return_borrow with "Hpub Hborrow") as "[Hpub _]".
    iEval (rewrite Qp.div_2) in "Hpub".
    iMod (replace_list _ _ _ _ _ _ _ n old y Hindex with "Hs Hpub Hy")
      as "(Hs & Hpub & Hdrop & %Hcommit)".
    iMod ("Hrelease" with "Hs Hpub Hdrop") as (after rs) "(Hs & Hpost & %Hdrop)".
    iDestruct (sequence_root_live with "Hs Hkeep") as %Hlive.
    iModIntro. iExists after, rs. iFrame. iPureIntro.
    split; first by apply ReadHit. split; last done. by apply (proj2 (proj2 Hcommit)).
  Qed.

  (* Construct and publish a complete singleton using the same create,
     fill and singleton_build relations as the existing client proofs. *)
  Lemma build_singleton γ η w roots x family y :
    sequence_heap w !! x = None ->
    is_class (sequence_heap w) (family_class effects family) ->
    sequence_store γ η w roots -∗ root γ y ==∗
    ∃ ready after rs, sequence_store γ η after rs ∗ root γ x ∗
      published γ η x 1 (fresh_header effects family) family [y] ∗
      ⌜singleton_build construction family y w (Returned x) ready /\
       sequence_heap after = sequence_heap ready /\
       contents arrays family after x = Some [y]⌝.
  Proof.
    iIntros (Hfresh Hclass) "Hs Hy".
    iMod (create_builder _ _ _ _ x family 1%Z ltac:(lia) Hfresh Hclass with "Hs")
      as "(Hs & Hb & %Hcreate)".
    iMod (fill_empty_slot _ _ _ _ x _ family (vacant 1) 0%Z y eq_refl with "Hs Hb Hy")
      as "(Hs & Hb & %Hfill)".
    iDestruct (ready_view _ _ _ _ _ _ _ [y] with "Hs Hb") as "(%Hready & Hx & Hd & Hs)".
    iMod (publish_builder _ _ _ _ _ _ _ [y] with "Hs [Hx Hd]") as "(Hs & Hpub & Hx & %Hafter)".
    { rewrite /builder. by iFrame. }
    iModIntro. iExists _, _, _. iFrame. iPureIntro.
    split; last exact Hafter.
    destruct (fill_singleton _ _ _ _ _ _ _ _ Hfill) as [_ [_ Hinstall]].
    eexists. split; [exact Hcreate|]. by split.
  Qed.


  (* A concrete reentrant release changes [old; next] to [value; next]
     and then reverses it. The caller still owns old after both changes. *)
  Example reverse_during_release γ η w roots x header old next value :
    let mid := put_payload w x header (Published ListPayload [value; next]) in
    let after := put_payload mid x header (Published ListPayload [next; value]) in
    on_item_release effects old mid after ->
    sequence_store γ η w roots -∗
    published γ η x 1 header ListPayload [old; next] -∗ root γ value ==∗
    ∃ rs, sequence_store γ η after rs ∗
      published γ η x 1 header ListPayload [next; value] ∗ root γ old ∗
      ⌜contents arrays ListPayload mid x = Some [value; next] /\
       contents arrays ListPayload after x = Some [next; value] /\
       list_replace arrays x [old; next] w 0 value (Returned tt) after /\
       live (sequence_heap after) old⌝.
  Proof.
    iIntros (mid after Hrelease) "Hs Hpub Hvalue".
    set (post := λ final, (⌜final = after⌝ ∗ published γ η x 1 header ListPayload [next; value])%I).
    iMod (retain_across_replacement _ _ _ _ x header [old; next] 0 old value post eq_refl
      with "Hs Hpub Hvalue []") as (final rs) "(Hs & Hpost & Hkeep & %Hresult)".
    { iIntros (r) "Hs Hlist Hdrop".
      iMod (release_sequence_root with "Hs Hdrop") as "Hs".
      iMod (reverse_list (λ _ _ _ _, False) with "Hs Hlist") as "(Hs & Hlist & _)".
      iModIntro. iExists after, _. rewrite /post. by iFrame. }
    iDestruct "Hpost" as "[%Heq Hlist]". subst final.
    iModIntro. iExists rs. iFrame. iPureIntro.
    split; [eapply public_contents; simpl; by rewrite lookup_insert_eq|].
    split; [eapply public_contents; simpl; by rewrite lookup_insert_eq|exact (proj2 Hresult)].
  Qed.

End Storage.
