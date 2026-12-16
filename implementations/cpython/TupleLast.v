From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage
  SequenceProducts Result OccupiedTuple.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary.
From SnakeEyes.CPython Require Import Increment CountWord ReferenceCounts ConstantCounts
  ReleaseCounts SequenceCheck ReservePool ListRows ListRuntime TupleCollectModel TupleCommit
  TuplePrivate TupleSetFrame TupleSet TupleFill TuplePublish DropContinuation LastReference
  TupleLastCounts TupleDisplace.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope Z_scope.

Section Last.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation rows := (list_rows token γ η ptr).
  Local Notation zero := (dying γ η ptr outside resident reserve rows).
  Local Notation installed := (installed_row γ η ptr effects).
  Local Notation stage := (OccupiedTuple.complete effects).
  Implicit Types (w mid : sequence_world Id) (x old y k : Id) (xs ys : list Id) (flags : Z).
  Local Notation last := (last_reference γ η ptr outside resident reserve rows).
  Local Notation building := (private_tuple γ ptr outside effects).
  Local Notation ready := (tuple_ready_row γ η ptr effects).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation model := (storage_construction effects).

  (* The old slot's root has just been returned to the caller. The
     builder still owns all other slots, including the replacement.
     No slot can alias old since its only root is already accounted for. *)
  Lemma prepare_private_last w x ys old :
    new_tuple_at effects w x ->
    building x (Some <$> ys) -∗ root γ old -∗ last old w None ==∗
    ⌜items_live (stage w x ys) ys ∧ old ∉ ys⌝ ∗
    ready x ys ∗ root γ x ∗ root γ old ∗ last old (stage w x ys) None.
  Proof.
    iIntros ([Hfresh Hclass]) "Hb Hold Hw".
    iDestruct "Hb" as "(%Hout & Hb & Hlo & Hhi & Htype & Hsize & Hsat & Harray & Hitems)".
    iDestruct "Hw" as (roots pool Hunique Hzero Hr)
      "(Hseq & Hothers & Hrows & Hreserve & Hone & Hupper)".
    iMod (transfer_tuple_roots with "Hseq Hitems") as (rest [Hpartition Hlive]) "Hseq".
    iAssert (⌜heap_closed (sequence_heap w) ∧ (∀ z, z ∈ rest -> live (sequence_heap w) z) ∧
      payloads w !! x = None ∧ old ∈ rest⌝)%I as %(Hclosed & Hroots & Habsent & Hin).
    { iDestruct "Hseq" as "(%Hconsistent & Hstore & _)".
      iDestruct (root_present with "Hstore Hold") as %Hin.
      iDestruct "Hstore" as "(%Hclosed & %Hroots & _)". iPureIntro.
      split; first done. split; first done. split; last done.
      destruct (payloads w !! x) as [[h phase]|] eqn:Hx; last done.
      have Hobj := Hconsistent _ _ _ Hx. rewrite /object_at Hfresh in Hobj. done. }
    iAssert (⌜old ≠ cls⌝)%I as %Htype.
    { destruct (decide (old = cls)) as [->|]; last done.
      iDestruct (low_count_agree with "Hone Hsat") as %Hbad. discriminate. }
    have Hx : old ≠ x.
    { destruct (Hroots old Hin) as [d Hd]. intros ->. rewrite /object_at Hfresh in Hd. done. }
    set left := rest ∖ {[+ old +]}.
    have Hrest : rest = left ⊎ {[+ old +]} by rewrite /left; multiset_solver.
    have Hroots' : roots = left ⊎ list_to_set_disj ys by multiset_solver.
    have Hnone : old ∉ ys.
    { intros Hy. have Hin' : old ∈ (list_to_set_disj ys : gmultiset Id)
        by apply elem_of_list_to_set_disj. multiset_solver. }
    have Hleft : ∀ z, z ∈ left -> live (sequence_heap w) z.
    { intros z Hz. apply Hroots. multiset_solver. }
    iEval (rewrite Hroots') in "Hothers".
    iDestruct (tuple_link_others ptr outside _ _ _ _ _ _ Hclosed Hleft Hfresh Hout Hlive Hclass
      Hx Htype Hnone Hzero with "Hothers Hlo Hhi Hsat") as "[%Hzero' Hothers]".
    iMod (prepare_row γ η effects w rest x ys (conj Hfresh Hclass) Hlive with "Hseq")
      as "(_ & Hfact & Hroot & Hseq)".
    iModIntro. iSplit.
    { iPureIntro. split; last done. intros z Hz. by apply live_insert, Hlive. }
    iFrame "Hroot Hold". iSplitL "Hb Htype Hsize Harray Hfact".
    { iEval (rewrite length_fmap) in "Hsize". iEval (rewrite tuple_slots_full) in "Harray".
      rewrite /tuple_ready_row /stored_tuple. by iFrame. }
    iExists (left ⊎ {[+ x +]}), pool.
    iSplit; first by iPureIntro; multiset_solver.
    iSplit.
    { iPureIntro. by rewrite -tuple_record -initialized_record in Hzero'. }
    iSplit; first by iPureIntro; apply residents_put.
    iFrame "Hreserve Hone Hupper".
    have Hafter : rest ⊎ {[+ x +]} = (left ⊎ {[+ x +]}) ⊎ {[+ old +]} by multiset_solver.
    iEval (rewrite Hafter) in "Hseq". iFrame "Hseq".
    iSplitL "Hothers".
    { by iEval (rewrite -tuple_record -initialized_record) in "Hothers". }
    rewrite /list_rows /OccupiedTuple.complete /put_payload /= big_sepM_insert; last done. by iFrame.
  Qed.

  (* A client with direct evidence of a last reference gets the exact
     postcondition of the deallocator. There is no retained branch. *)
  Theorem wp_client_displace_last client e api dealloc w x xs iv i old y flags after (Q : iProp Σ) :
    val_to_Z iv i64 = Some i -> at_index xs i = Some old ->
    feature flags (1 ≪ 26) = true -> new_tuple_at effects w x ->
    let ys := replace_at xs i y in
    let mid := stage w x ys in
    on_item_release effects old mid after ->
    fntbl_entry client (impl_client_tuple_fill api) -∗
    tuple_set_entries e api -∗ xdecref_entries (ts_xdec e) dealloc -∗
    type_flags (ptr cls) flags -∗ building x (Some <$> xs) -∗ root γ y -∗ last old w None -∗
    (⌜old ∉ ys⌝ -∗ installed x ys flags -∗ zero old mid None -∗
      WP call_ptr dealloc (ptr old) {{ _, installed x ys flags ∗ runtime after None ∗ Q }}) -∗
    WP call_three client (ptr x) iv (ptr y) {{ v,
      ⌜v = i2v 0 i32 ∧ old ∉ ys ∧
         Construction.fill model TuplePayload x (Some <$> xs) i y (stage w x xs)
           (Some <$> ys) (Returned tt) after⌝ ∗
      installed x ys flags ∗ runtime after None ∗ Q }}.
  Proof.
    iIntros (Hiv Hi Hflag Hfresh ys mid Hrelease) "Hfn Hapi Hdec Hflags Hb Hy Hw Hnext".
    iApply (wp_forward_three _ _ (IntOp ssize_t) with "Hfn");
      [exact (val_to_Z_length _ _ _ Hiv) | exact (mem_cast_id_int _ _ _ Hiv) |].
    iApply (wp_tuple_replace γ ptr outside effects e api x _ iv i _ y flags _
      Hiv (slot_at _ _ _ Hi) Hflag with "Hapi Hflags Hb Hy").
    iIntros "Hflags Hb Hold". iEval (rewrite replace_full) in "Hb".
    iApply fupd_wp.
    iMod (prepare_private_last w x ys old Hfresh with "Hb Hold Hw")
      as "(%Hfacts & Hready & Hroot & Hold & Hw)".
    destruct Hfacts as [Hlive Hnone]. iModIntro.
    iApply (wp_drop_last γ η ptr outside resident reserve rows (ts_xdec e)
      dealloc old mid None _ with "Hdec Hold Hw"). iIntros "Hdying".
    iPoseProof ("Hnext" with "[] [$Hflags $Hready $Hroot] Hdying") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (v) "$". iPureIntro.
    split; first done. split; first done.
    exact (commit_then_drop effects w x xs i old y after Hi Hlive Hrelease).
  Qed.
End Last.
