From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction
  SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import PointerArray Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime Increment CountWord SizeDispatch Payload TupleCollectCode
  TupleArrayFrame TupleCollectModel TupleCounts.

Local Open Scope Z_scope.

Section Commit.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation rows := (list_rows token γ η ptr).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation counts := (physical_counts ptr (λ _, outside)).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation header := (fresh_header effects TuplePayload).
  Implicit Types (w : sequence_world Id) (x y : Id) (xs ys : list Id) (roots : gmultiset Id).

  Definition stored_tuple x ys :=
    (loc_in_bounds (ptr x) (ly_size struct_tupleobject) ∗ object_type (ptr x) (ptr cls) ∗
     var_size (ptr x) (length ys) ∗ pointer_array (tuple_start (ptr x)) 1 (ptr <$> ys))%I.

  (* The list runtime stores all list rows. A tuple's immutable inline
     storage and matching publication token are returned to the caller. *)
  Definition tuple_row x ys :=
    (published γ η x 1 header TuplePayload ys ∗ stored_tuple x ys)%I.

  Lemma tuple_record ys :
    sequence_record header (Published TuplePayload ys) = ObjectRecord cls (TupleItems ys) ∅ [].
  Proof. by rewrite /sequence_record /= initialized_full. Qed.

  (* The construction contract stops at a completely filled private
     tuple. Publication changes its phase, preserving its object record. *)
  Definition tuple_ready_world w x ys :=
    put_payload w x header (PrivateSlots TuplePayload (Some <$> ys)).

  Definition tuple_ready_row x ys :=
    (payload_fact γ η x 1 header (PrivateSlots TuplePayload (Some <$> ys)) ∗
      stored_tuple x ys)%I.

  (* The graph update is independent of how the physical counts are
     presented, including when one exact count is kept separate. *)
  Lemma prepare_row w roots x ys :
    new_tuple_at effects w x -> items_live w ys ->
    sequence_store γ η w roots ==∗
    ⌜complete_build (storage_construction effects) TuplePayload ys w (Returned x)
      (tuple_ready_world w x ys)⌝ ∗
    payload_fact γ η x 1 header (PrivateSlots TuplePayload (Some <$> ys)) ∗
    root γ x ∗ sequence_store γ η (tuple_ready_world w x ys) (roots ⊎ {[+ x +]}).
  Proof.
    iIntros ([Hfresh Hclass] Hlive) "Hseq".
    iMod (create_builder effects γ η w roots x TuplePayload (Z.of_nat (length ys))
      (Nat2Z.is_nonneg _) Hfresh Hclass with "Hseq") as "(Hseq & Hb & %Hcreate)".
    iMod (fill_batch effects _ _ _ _ _ _ _ ys with "Hseq Hb") as "(Hseq & Hb & %Hinstall)".
    { intros z Hz. by apply live_insert, Hlive. }
    rewrite put_again in Hinstall. iEval (rewrite put_again) in "Hseq".
    iDestruct (ready_view effects _ _ _ _ _ _ _ ys with "Hseq Hb")
      as "(%Hcontents & Hroot & Hready & Hseq)".
    iModIntro. iSplit.
    { iPureIntro. eexists. split; first exact Hcreate. by split. }
    by iFrame.
  Qed.

  Theorem tuple_prepare w roots pool x ys :
    residents_live resident w -> new_tuple_at effects w x -> outside x = 0%nat ->
    items_live w ys ->
    sequence_store γ η w roots -∗
    counts (sequence_heap w) (roots ⊎ list_to_set_disj ys) -∗
    upper_words ptr (sequence_heap w) -∗ rows w -∗ reserve pool None -∗
    low_count (ptr x) 1 -∗ upper_half (ptr x) -∗ low_count (ptr cls) (max_int u32) -∗
    stored_tuple x ys ==∗
    ⌜complete_build (storage_construction effects) TuplePayload ys w (Returned x) (tuple_ready_world w x ys)⌝ ∗
    tuple_ready_row x ys ∗ root γ x ∗ runtime (tuple_ready_world w x ys) None.
  Proof.
    iIntros (Hr [Hfresh Hclass] Houtside Hlive)
      "Hseq Hcounts Hupper Hrows Hreserve Hlo Hhi Hsat Hstored".
    iAssert (⌜heap_closed (sequence_heap w) ∧ (∀ y, y ∈ roots -> live (sequence_heap w) y) ∧
      payloads w !! x = None⌝)%I as %[Hclosed [Hroots Habsent]].
    { iDestruct "Hseq" as "(%Hconsistent & (%Hclosed & %Hroots & _) & _)".
      iPureIntro. split; first done. split; first done.
      destruct (payloads w !! x) as [[h phase]|] eqn:Hx; last done.
      have Hobj := Hconsistent _ _ _ Hx. rewrite /object_at Hfresh in Hobj. done. }
    iDestruct (tuple_link_counts ptr outside _ _ _ _ ys Hclosed Hroots Hfresh Houtside Hlive Hclass
      with "Hcounts Hlo Hsat") as "Hcounts".
    iMod (prepare_row w roots x ys (conj Hfresh Hclass) Hlive with "Hseq")
      as "($ & Hready & Hroot & Hseq)". iModIntro.
    iSplitL "Hready Hstored"; first by iFrame.
    iFrame "Hroot". iExists (roots ⊎ {[+ x +]}), pool.
    iSplit; first by iPureIntro; apply residents_put.
    iFrame "Hseq Hreserve".
    iSplitL "Hcounts".
    { by iEval (rewrite -tuple_record -initialized_record) in "Hcounts". }
    iSplitL "Hhi Hupper".
    { rewrite /upper_words /tuple_ready_world /put_payload /= big_sepM_insert; last done. by iFrame. }
    rewrite /list_rows /tuple_ready_world /put_payload /= big_sepM_insert; last done. by iFrame.
  Qed.

  Lemma publish_ready_tuple w x ys err :
    tuple_ready_row x ys -∗ root γ x -∗ runtime w err ==∗
    tuple_row x ys ∗ root γ x ∗ runtime (copied effects w TuplePayload x ys) err.
  Proof.
    iIntros "[Hready Hstored] Hroot Hw".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (payload_lookup with "Hseq Hready") as %Hrow.
    iMod (publish_builder effects _ _ _ _ _ _ _ ys with "Hseq [$Hroot $Hready]")
      as "(Hseq & Hpub & Hroot & %Hafter)".
    destruct Hafter as [Hheap _].
    iModIntro. iSplitL "Hpub Hstored"; first by iFrame.
    iFrame "Hroot". iExists roots, pool.
    iSplit; first by iPureIntro; apply residents_put.
    iFrame "Hseq Hreserve". rewrite /copied Hheap. iFrame "Hcounts Hupper".
    iEval (rewrite /list_rows (big_sepM_delete _ _ _ _ Hrow)) in "Hrows".
    by rewrite /list_rows /put_payload /= big_sepM_insert_delete.
  Qed.

  Theorem tuple_commit w roots pool x ys :
    residents_live resident w -> new_tuple_at effects w x -> outside x = 0%nat ->
    items_live w ys ->
    sequence_store γ η w roots -∗
    counts (sequence_heap w) (roots ⊎ list_to_set_disj ys) -∗
    upper_words ptr (sequence_heap w) -∗ rows w -∗ reserve pool None -∗
    low_count (ptr x) 1 -∗ upper_half (ptr x) -∗ low_count (ptr cls) (max_int u32) -∗
    stored_tuple x ys ==∗
    tuple_row x ys ∗ root γ x ∗ runtime (copied effects w TuplePayload x ys) None.
  Proof.
    iIntros (Hr Hnew Hout Hlive) "Hseq Hcounts Hupper Hrows Hreserve Hlo Hhi Hsat Hstored".
    iMod (tuple_prepare _ _ _ _ _ Hr Hnew Hout Hlive
      with "Hseq Hcounts Hupper Hrows Hreserve Hlo Hhi Hsat Hstored")
      as "(_ & Hready & Hroot & Hw)".
    iMod (publish_ready_tuple with "Hready Hroot Hw") as "(Hrow & Hroot & Hw)".
    iEval (rewrite /copied /tuple_ready_world put_again) in "Hw". iModIntro. by iFrame.
  Qed.
End Commit.
