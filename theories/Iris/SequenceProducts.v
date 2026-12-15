From Stdlib Require Import ZArith List Lia.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction Sequence SequenceStorage
  SequenceCopies SequenceProducts.
From SnakeEyes.Iris Require Import Ownership Allocation SequenceStorage.

Section Products.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)} {E : Type}.
  Variable effects : sequence_effects Id E.
  Implicit Types (γ : object_names) (η : gname) (w : sequence_world Id)
    (rs : gmultiset Id) (x y z : Id) (header : sequence_header Id)
    (family : array_kind) (items : list Id) (arg : operand Id).

  Lemma store_valid γ η w rs :
    sequence_store γ η w rs -∗ ⌜consistent w /\ heap_closed (sequence_heap w)⌝.
  Proof. iIntros "(%Hok & Hs & _)". iDestruct (store_closed with "Hs") as %Hheap. done. Qed.

  Lemma root_published γ η w rs family x items :
    stored w family x items ->
    sequence_store γ η w rs ==∗ sequence_store γ η w (rs ⊎ {[+ x +]}) ∗ root γ x.
  Proof.
    iIntros ((header & Hrow)) "Hs". iDestruct (store_valid with "Hs") as %[Hok _].
    iApply (root_from_sequence with "Hs"). eexists. by apply Hok.
  Qed.

  (* One implementation strategy allocates a private builder, fills
     it from live graph edges and publishes the complete sequence. *)
  Lemma copy_live_items γ η w rs family y items :
    items_live w items -> sequence_heap w !! y = None ->
    is_class (sequence_heap w) (family_class effects family) ->
    sequence_store γ η w rs ==∗
    sequence_store γ η (copied effects w family y items) (rs ⊎ {[+ y +]}) ∗
    published γ η y 1 (fresh_header effects family) family items ∗ root γ y.
  Proof.
    iIntros (Hlive Hfresh Hclass) "Hs".
    iMod (create_builder effects γ η w rs y family (Z.of_nat (length items))
      (Nat2Z.is_nonneg _) Hfresh Hclass with "Hs") as "(Hs & Hb & _)".
    iMod (fill_batch effects _ _ _ _ _ _ _ items with "Hs Hb") as "(Hs & Hb & _)".
    { intros z Hz. by apply live_insert, Hlive. }
    iMod (publish_builder effects _ _ _ _ _ _ _ _ with "Hs Hb") as "(Hs & Hy & Hr & _)".
    iEval (rewrite !put_again) in "Hs". by iFrame.
  Qed.

  Lemma copy_combined γ η w rs family x arg items y :
    combined w family x arg items -> sequence_heap w !! y = None ->
    is_class (sequence_heap w) (family_class effects family) ->
    let after := copied effects w family y items in
    sequence_store γ η w rs ==∗
    sequence_store γ η after (rs ⊎ {[+ y +]}) ∗
    published γ η y 1 (fresh_header effects family) family items ∗ root γ y ∗
    ⌜copy_product effects family x arg w y after /\ y ≠ x /\
      forall k z old, stored w k z old -> stored after k z old⌝.
  Proof.
    iIntros (Hcombined Hfresh Hclass after) "Hs".
    iDestruct (store_valid with "Hs") as %[Hok Hheap].
    have Hlive := combined_live _ _ _ _ _ Hok Hheap Hcombined.
    iMod (copy_live_items _ _ _ _ _ _ _ Hlive Hfresh Hclass with "Hs") as "($ & $ & $)".
    iModIntro. iPureIntro.
    have Hcopy : copy_product effects family x arg w y after by exists items.
    destruct (copy_preserves_inputs _ _ _ _ _ _ _ Hok Hcopy) as (Hneq & _ & Hstored).
    done.
  Qed.

  Lemma repeat_copy γ η w rs family x q header items n y :
    sequence_heap w !! y = None -> is_class (sequence_heap w) (family_class effects family) ->
    let after := copied effects w family y (repeat_items n items) in
    sequence_store γ η w rs -∗ published γ η x q header family items ==∗
    sequence_store γ η after (rs ⊎ {[+ y +]}) ∗ published γ η x q header family items ∗
    published γ η y 1 (fresh_header effects family) family (repeat_items n items) ∗ root γ y ∗
    ⌜copy_product effects family x (RepeatBy n) w y after /\ y ≠ x⌝.
  Proof.
    iIntros (Hfresh Hclass after) "Hs Hx".
    iDestruct (payload_lookup with "Hs Hx") as %Hx.
    iMod (copy_combined γ η w rs family x (RepeatBy n) (repeat_items n items) y
      with "Hs") as "(Hs & Hy & Hr & %Hcopy)"; [|done|done|].
    { exists items. split; first by exists header. done. }
    iModIntro. iFrame. iPureIntro. tauto.
  Qed.

  Lemma concat_copy γ η w rs family x p a left y q b right z :
    sequence_heap w !! z = None -> is_class (sequence_heap w) (family_class effects family) ->
    let after := copied effects w family z (left ++ right) in
    sequence_store γ η w rs -∗ published γ η x p a family left -∗
    published γ η y q b family right ==∗
    sequence_store γ η after (rs ⊎ {[+ z +]}) ∗
    published γ η x p a family left ∗ published γ η y q b family right ∗
    published γ η z 1 (fresh_header effects family) family (left ++ right) ∗ root γ z ∗
    ⌜copy_product effects family x (ConcatWith y) w z after /\ z ≠ x /\ z ≠ y⌝.
  Proof.
    iIntros (Hfresh Hclass after) "Hs Hx Hy".
    iDestruct (payload_lookup with "Hs Hx") as %Hx.
    iDestruct (payload_lookup with "Hs Hy") as %Hy.
    iDestruct (store_valid with "Hs") as %[Hok _].
    iMod (copy_combined γ η w rs family x (ConcatWith y) (left ++ right) z
      with "Hs") as "(Hs & Hz & Hr & %Hcopy)"; [|done|done|].
    { exists left. split; first by exists a. exists right. split; first by exists b. done. }
    iModIntro. iFrame. iPureIntro.
    destruct (copy_preserves_inputs _ _ _ _ _ _ _ Hok (proj1 Hcopy)) as (Hleft & Hright & _).
    by split; [apply Hcopy|split].
  Qed.

  Lemma repeat_copy_borrow γ η w rs family x q header items n block i value y :
    (0 <= block < n)%Z -> at_index items i = Some value ->
    sequence_heap w !! y = None -> is_class (sequence_heap w) (family_class effects family) ->
    let after := copied effects w family y (repeat_items n items) in
    let position := (block * Z.of_nat (length items) + i)%Z in
    sequence_store γ η w rs -∗ published γ η x q header family items ==∗
    sequence_store γ η after (rs ⊎ {[+ y +]} ⊎ {[+ value +]}) ∗
    published γ η x q header family items ∗ root γ y ∗
    published γ η y (1/2) (fresh_header effects family) family (repeat_items n items) ∗
    structural_borrow γ η y (1/2) family position value ∗ root γ value.
  Proof.
    iIntros (Hblock Hitem Hfresh Hclass after position) "Hs Hx".
    iMod (repeat_copy _ _ _ _ _ _ _ _ _ n _ Hfresh Hclass with "Hs Hx")
      as "(Hs & Hx & Hy & Hr & _)".
    iDestruct (borrow_index _ _ _ _ _ _ _ _ _ (repeat_at_index _ _ _ _ _ Hblock Hitem)
      with "Hy") as "[Hy Hborrow]".
    iMod (promote_borrow effects with "Hs Hborrow") as "(Hs & Hborrow & Hvalue)". by iFrame.
  Qed.

  Lemma reuse_published_tuple γ η w rs x arg y :
    reuse_tuple x arg w y -> sequence_store γ η w rs ==∗
    sequence_store γ η w (rs ⊎ {[+ y +]}) ∗ root γ y.
  Proof.
    iIntros ((items & _ & Hy)) "Hs". iApply (root_published _ _ _ _ _ _ _ Hy with "Hs").
  Qed.

  (* Growing the list keeps all old edges, so there are no displaced
     objects to release. A self-concatenation uses one full payload fact. *)
  Lemma grow_list γ η w rs x header items arg updated :
    (match arg with RepeatBy n => (0 < n)%Z | ConcatWith _ => True end) ->
    combined w ListPayload x arg updated ->
    let after := put_payload w x header (Published ListPayload updated) in
    sequence_store γ η w rs -∗ published γ η x 1 header ListPayload items ==∗
    sequence_store γ η after (rs ⊎ {[+ x +]}) ∗
    published γ η x 1 header ListPayload updated ∗ root γ x ∗
    ⌜inplace_product effects x arg w after⌝.
  Proof.
    iIntros (Hkeep Hcombined after) "Hs Hx".
    iDestruct (payload_lookup with "Hs Hx") as %Hrow.
    iDestruct (store_valid with "Hs") as %[Hok Hheap].
    have Hlive := combined_live _ _ _ _ _ Hok Hheap Hcombined.
    iMod (SequenceStorage.update_payload _ _ _ _ _ _ _ _ (ModifyList items updated)
      (proj2 (full_slots_live _ _) Hlive) with "Hs Hx") as "[Hs Hx]".
    iMod (root_published _ _ _ _ ListPayload x updated with "Hs") as "[Hs Hr]".
    { exists header. by rewrite /= lookup_insert_eq. }
    iModIntro. iFrame. iPureIntro. exists header, items, updated.
    split; first done. split; first done. destruct arg; first done.
    by rewrite (proj2 (Z.leb_gt _ _) Hkeep).
  Qed.

  Lemma repeat_inplace γ η w rs x header items n :
    (0 < n)%Z ->
    let after := put_payload w x header (Published ListPayload (repeat_items n items)) in
    sequence_store γ η w rs -∗ published γ η x 1 header ListPayload items ==∗
    sequence_store γ η after (rs ⊎ {[+ x +]}) ∗
    published γ η x 1 header ListPayload (repeat_items n items) ∗ root γ x ∗
    ⌜inplace_product effects x (RepeatBy n) w after⌝.
  Proof.
    iIntros (Hn after) "Hs Hx". iDestruct (payload_lookup with "Hs Hx") as %Hrow.
    iApply (grow_list with "Hs Hx"); first done.
    exists items. split; first by exists header. done.
  Qed.

  Lemma self_concat γ η w rs x header items :
    let after := put_payload w x header (Published ListPayload (items ++ items)) in
    sequence_store γ η w rs -∗ published γ η x 1 header ListPayload items ==∗
    sequence_store γ η after (rs ⊎ {[+ x +]}) ∗
    published γ η x 1 header ListPayload (items ++ items) ∗ root γ x ∗
    ⌜inplace_product effects x (ConcatWith x) w after⌝.
  Proof.
    iIntros (after) "Hs Hx". iDestruct (payload_lookup with "Hs Hx") as %Hrow.
    iApply (grow_list with "Hs Hx"); first done.
    exists items. split; first by exists header. exists items. split; first by exists header. done.
  Qed.
End Products.
