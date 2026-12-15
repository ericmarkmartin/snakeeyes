From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed Construction Objects SequenceStorage TuplePack.
From SnakeEyes.Iris Require Import Contract Effects ArgumentList Ownership RootList SequenceStorage.

Section Contract.
  Context {Σ : gFunctors} {W Id E H N : Type}.
  Variable m : tuple_model W Id E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : H -> Id -> iProp Σ.
  Variable count : N -> Z -> Prop.

  (* One entry per arity, with no implicit loads from a foreign va_list.
     The count must match the actual list passed at this call site. *)
  Definition pack_spec arity (entry : binding Σ (N * list H) (api_result Id E)) :=
    (□ ∀ n (args loans : list (H * Id)) w,
       ⌜length args = arity ∧ count n (Z.of_nat arity) ∧ covers loans args⌝ -∗
       borrowed_list receiver loans -∗ runtime w None -∗
       run_effect runtime entry (n,args.*1) (pack m args.*2) w
         (λ _ _, borrowed_list receiver loans))%I.
End Contract.

Section Storage.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Context {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable empty : Id.
  Local Notation m := (storage_packing effects empty).
  Local Notation family := TuplePayload.

  Lemma pack_empty γ η w roots q header :
    sequence_store γ η w roots -∗ published γ η empty q header family [] ==∗
    sequence_store γ η w (roots ⊎ {[+ empty +]}) ∗ published γ η empty q header family [] ∗
    root γ empty ∗ ⌜pack m [] w (Returned empty) w⌝.
  Proof.
    iIntros "Hs Hem". iDestruct (payload_lookup with "Hs Hem") as %Hrow.
    iAssert ⌜live (sequence_heap w) empty⌝%I as %Hlive.
    { iDestruct "Hs" as "(%Hconsistent & _)". iPureIntro. by eexists; apply Hconsistent. }
    iMod (root_from_sequence _ _ _ _ empty Hlive with "Hs") as "[$ $]".
    iModIntro. iFrame. iPureIntro. split; first done. split; first done.
    by eapply public_contents.
  Qed.

  Lemma pack_nonempty γ η w roots x loans items :
    items ≠ [] -> covers loans items ->
    sequence_heap w !! x = None -> is_class (sequence_heap w) (family_class effects family) ->
    let header := fresh_header effects family in
    sequence_store γ η w roots -∗ list_roots γ loans ==∗
    ∃ after, ⌜pack m items w (Returned x) after⌝ ∗
      sequence_store γ η after (roots ⊎ {[+ x +]}) ∗ published γ η x 1 header family items ∗
      root γ x ∗ list_roots γ loans.
  Proof.
    iIntros (Hnonempty Hcover Hfresh Hclass header) "Hs Hargs".
    set (n := Z.of_nat (length items)).
    set (start := put_payload w x header (PrivateSlots family (vacant n))).
    set (ready := put_payload start x header (PrivateSlots family (Some <$> items))).
    iMod (create_builder effects γ η w roots x family n (Nat2Z.is_nonneg _) Hfresh Hclass
      with "Hs") as "(Hs & Hb & %Hcreate)".
    iAssert ⌜items_live start items⌝%I as %Hlive.
    { iDestruct "Hs" as "(_ & Hheap & _)".
      iDestruct (list_roots_live with "Hheap Hargs") as %Hargs.
      iPureIntro. intros y Hy. apply (proj1 (Forall_forall _ _) Hargs y (Hcover _ Hy)). }
    iMod (fill_batch effects _ _ _ _ _ _ _ items Hlive with "Hs Hb") as "(Hs & Hb & %Hfill)".
    have Hrow : payloads ready !! x = Some (header, PrivateSlots family (Some <$> items)).
    { by rewrite /ready /= lookup_insert_eq. }
    iMod (publish_builder effects γ η ready _ x header family items with "Hs Hb")
      as "(Hs & Ht & Hr & %Hpub)".
    iModIntro. iExists _. iFrame. iPureIntro. destruct items as [|a items]; first done.
    exists ready. split.
    - exists start. split; first done. split; first done. by eapply ready_contents.
    - split; last exact (proj2 Hpub). by exists header,(a :: items).
  Qed.

  Lemma repeat_one_root γ η w roots x y :
    sequence_heap w !! x = None -> is_class (sequence_heap w) (family_class effects family) ->
    sequence_store γ η w roots -∗ root γ y ==∗
    ∃ after, ⌜pack m [y;y] w (Returned x) after⌝ ∗
      sequence_store γ η after (roots ⊎ {[+ x +]}) ∗
      published γ η x 1 (fresh_header effects family) family [y;y] ∗ root γ x ∗ root γ y.
  Proof.
    iIntros (Hfresh Hclass) "Hs Hy".
    iMod (pack_nonempty γ η w roots x [y] [y;y] ltac:(done) (covers_twice y) Hfresh Hclass
      with "Hs [Hy]") as (after Hpack) "(Hs & Ht & Hr & Hy)"; first by rewrite /list_roots /= right_id.
    iEval (rewrite /list_roots /= right_id) in "Hy". iModIntro. iExists after. by iFrame.
  Qed.
End Storage.
