From Stdlib Require Import ZArith List Lia.
From iris.base_logic.lib Require Import ghost_map.
From iris.proofmode Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Result Indexed Construction SequenceStorage
  SequenceProducts ArrayTransfer.
From SnakeEyes.Iris Require Import Ownership RootList SequenceStorage.

Section Transfer.
  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)} {E : Type}.
  Variable effects : sequence_effects Id E.
  Variable γ : object_names.
  Variable η : gname.
  Variable w : sequence_world Id.
  Variable y : Id.
  Variable k : array_kind.
  Local Notation header := (fresh_header effects k).
  Local Notation store := (sequence_store γ η).
  Local Notation build := (builder γ η y header k).
  Local Notation stage := (staged effects w y k).
  Local Notation final := (copied effects w k y).
  Implicit Types (rs : gmultiset Id) (xs rest : list Id).

  (* One incoming root is spent per step, including on a repeated
     identity. The exact multiset rs accounts for all framed roots. *)
  Lemma consume rs xs rest :
    store (stage xs (length rest)) (rs ⊎ list_to_set_disj rest) -∗
    build (partial xs (length rest)) -∗ list_roots γ rest ==∗
    store (stage (xs ++ rest) 0) rs ∗ build (Some <$> (xs ++ rest)) ∗
    ⌜writes effects w y k xs rest⌝.
  Proof.
    revert xs. induction rest as [|x rest IH]; iIntros (xs) "Hs Hb Hr".
    - rewrite app_nil_r. iEval (rewrite list_to_set_disj_nil right_id_L) in "Hs".
      iEval (rewrite end_slots) in "Hb". by iFrame.
    - iEval (rewrite list_roots_cons) in "Hr". iDestruct "Hr" as "[Hx Hr]".
      iMod (fill_empty_slot effects γ η (stage xs (S (length rest))) _
        y header k _ _ x (vacant_at xs (length rest)) with "Hs Hb Hx") as "(Hs & Hb & %Hfill)".
      have Hnext : put_payload (stage xs (S (length rest))) y header
        (PrivateSlots k (partial (xs ++ [x]) (length rest))) =
        stage (xs ++ [x]) (length rest) by rewrite /staged put_again.
      have Hrest : (rs ⊎ list_to_set_disj (x :: rest)) ∖ {[+ x +]} =
        rs ⊎ list_to_set_disj rest by rewrite list_to_set_disj_cons; multiset_solver.
      iEval (rewrite advance Hnext Hrest) in "Hs".
      iEval (rewrite advance) in "Hb". rewrite advance Hnext in Hfill.
      iMod (IH (xs ++ [x]) with "Hs Hb Hr") as "(Hs & Hb & %Htail)".
      iModIntro. rewrite (app_assoc xs [x] rest).
      iFrame. iPureIntro. split; done.
  Qed.

  Lemma materialize rs xs :
    sequence_heap w !! y = None ->
    is_class (sequence_heap w) (family_class effects k) ->
    store w (rs ⊎ list_to_set_disj xs) -∗ list_roots γ xs ==∗
    store (final xs) (rs ⊎ {[+ y +]}) ∗
    published γ η y 1 header k xs ∗ root γ y ∗
    ⌜transferred effects w y k xs⌝.
  Proof.
    iIntros (Hfresh Hclass) "Hs Hr".
    iMod (create_builder effects γ η w _ y k (offset xs) (Nat2Z.is_nonneg _)
      Hfresh Hclass with "Hs") as "(Hs & Hb & %Hcreate)".
    have Hrs : (rs ⊎ list_to_set_disj xs) ⊎ {[+ y +]} =
      (rs ⊎ {[+ y +]}) ⊎ list_to_set_disj xs by multiset_solver.
    iEval (rewrite (begin_slots xs) Hrs) in "Hs".
    iEval (rewrite (begin_slots xs)) in "Hb".
    iMod (consume _ [] xs with "Hs Hb Hr") as "(Hs & Hb & %Hsteps)".
    iMod (publish_builder effects γ η _ _ y header k xs with "Hs Hb") as "(Hs & $ & $ & %Hout)".
    have Hend : put_payload (stage ([] ++ xs) 0) y header (Published k xs) = final xs
      by rewrite /staged put_again.
    iEval (rewrite Hend) in "Hs". iFrame "Hs". iModIntro.
    iPureIntro. constructor; try done.
    - by rewrite (begin_slots xs) in Hcreate.
    - destruct Hout as [_ Hcontents]. by rewrite Hend in Hcontents.
  Qed.

  (* The published slots support ordinary structural borrows.
     Promotion spends no additional input reference. *)
  Lemma read_back rs xs n v :
    sequence_heap w !! y = None ->
    is_class (sequence_heap w) (family_class effects k) ->
    at_index xs n = Some v ->
    store w (rs ⊎ list_to_set_disj xs) -∗ list_roots γ xs ==∗
    store (final xs) ((rs ⊎ {[+ y +]}) ⊎ {[+ v +]}) ∗
    published γ η y 1 header k xs ∗ root γ y ∗ root γ v ∗
    ⌜transferred effects w y k xs ∧
      array_read (storage_arrays effects) xs (final xs) n (Returned v) (final xs)⌝.
  Proof.
    iIntros (Hfresh Hclass Hi) "Hs Hr".
    iMod (materialize rs xs Hfresh Hclass with "Hs Hr") as "(Hs & Hpub & $ & %Ht)".
    iDestruct (borrow_index _ _ _ _ _ _ _ _ _ Hi with "Hpub") as "[Hpart Hloan]".
    iMod (promote_borrow effects _ _ _ _ _ _ _ _ _ with "Hs Hloan") as "($ & Hloan & $)".
    iDestruct (return_borrow _ _ _ _ _ _ _ _ _ _ with "Hpart Hloan") as "[Hpub _]".
    iEval (rewrite Qp.half_half) in "Hpub". iFrame. iModIntro. iPureIntro.
    split; first done. by apply ReadHit.
  Qed.

  (* Turn a sequence of live yields into individual root occurrences.
     The graph and all existing payload permissions are preserved. *)
  Lemma acquire rs xs :
    items_live w xs ->
    store w rs ==∗ store w (rs ⊎ list_to_set_disj xs) ∗ list_roots γ xs.
  Proof.
    iIntros (Hlive) "(%Hconsistent & Hs & Hmap)".
    iMod (acquire_list_roots γ _ rs xs with "Hs") as "[Hs $]".
    { by apply Forall_forall. }
    iModIntro. by iFrame.
  Qed.

  Lemma from_live rs xs :
    items_live w xs ->
    sequence_heap w !! y = None ->
    is_class (sequence_heap w) (family_class effects k) ->
    store w rs ==∗
    store (final xs) (rs ⊎ {[+ y +]}) ∗
    published γ η y 1 header k xs ∗ root γ y ∗
    ⌜transferred effects w y k xs⌝.
  Proof.
    iIntros (Hlive Hfresh Hclass) "Hs".
    iMod (acquire rs xs Hlive with "Hs") as "[Hs Hr]".
    by iApply (materialize rs xs Hfresh Hclass with "Hs Hr").
  Qed.
End Transfer.
