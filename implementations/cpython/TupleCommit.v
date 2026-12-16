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
    iMod (copy_live_items effects _ _ _ _ TuplePayload x ys Hlive Hfresh Hclass with "Hseq")
      as "(Hseq & Hpub & Hroot)".
    iModIntro. iSplitL "Hpub Hstored"; first by iFrame.
    iFrame "Hroot". iExists (roots ⊎ {[+ x +]}), pool.
    iSplit; first by iPureIntro; apply residents_put.
    iFrame "Hseq Hreserve".
    iSplitL "Hcounts".
    { by iEval (rewrite -tuple_record) in "Hcounts". }
    iSplitL "Hhi Hupper".
    { rewrite /upper_words /copied /put_payload /= big_sepM_insert; last done. by iFrame. }
    rewrite /list_rows /copied /put_payload /= big_sepM_insert; last done. by iFrame.
  Qed.
End Commit.
