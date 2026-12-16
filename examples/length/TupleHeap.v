From SnakeEyes.Runtime Require Import Objects Indexed TupleView GraphTuple.
From SnakeEyes.Iris Require Import Ownership.
From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import TypeOps FeatureSizes Payload IndexFields ListSetWrite ReferenceCounts.

(* The tuple's inline array owns one cell per occurrence. Equality
   of two projected objects never identifies their cell addresses. *)
Section Heap.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Local Notation address := (λ _ : object_heap Id, ptr).
  Implicit Types (x y : Id) (items : list Id) (h : object_heap Id) (i : Z).

  Definition tuple_cells x items : iProp Σ :=
    ([∗ list] k ↦ y ∈ items, tuple_entry (ptr x) (Z.of_nat k) (ptr y) ∗
      ⌜(ptr y).2 ≠ 0⌝ ∗ loc_in_bounds (ptr y) 0)%I.

  Definition tuple_memory x (entry : option (object_record Id)) : iProp Σ :=
    match entry with
    | Some d =>
        match kind d with
        | TupleItems items =>
            has_feature (ptr x) (index_bit TuplePayload) ∗
            var_size (ptr x) (Z.of_nat (length items)) ∗ tuple_cells x items
        | _ => emp
        end
    | None => emp
    end%I.

  Definition tuple_storage h : iProp Σ :=
    ([∗ map] x ↦ entry ∈ h, tuple_memory x entry)%I.

  Local Notation selected h x items i :=
    (selected_cell live address TuplePayload (ptr x) h i (at_index items i)).

  Lemma tuple_cell_at h x items i :
    heap_closed h -> read_tuple h x = Some items ->
    tuple_cells x items -∗ selected h x items i ∗
      (selected h x items i -∗ tuple_cells x items).
  Proof.
    iIntros (Hclosed Hread) "Hcells". destruct (at_index items i) as [y|] eqn:Hi.
    - have Hlive := tuple_hit_live h x items i y Hclosed Hread Hi.
      have Hlookup := at_index_lookup _ _ _ Hi.
      have Hindex : Z.of_nat (Z.to_nat i) = i.
      { apply Z2Nat.id. rewrite /at_index in Hi.
        destruct (i <? 0)%Z eqn:Hneg; first done. by apply Z.ltb_ge. }
      iDestruct (big_sepL_lookup_acc _ _ _ _ Hlookup with "Hcells") as
        "[(Hcell & %Hnz & #Hbounds) Hclose]".
      iEval (rewrite Hindex) in "Hcell". iSplitL "Hcell".
      + rewrite /selected_cell. iSplit; first done. by iFrame "Hbounds Hcell".
      + iIntros "(_ & _ & Hcell)". iApply "Hclose". rewrite Hindex. by iFrame "Hbounds Hcell".
    - by iSplit; [done|iIntros "_"].
  Qed.

  Lemma tuple_fields_at h x items i :
    heap_closed h -> read_tuple h x = Some items ->
    tuple_storage h -∗
      array_fields live address TuplePayload (ptr x) h items i ∗
      (array_fields live address TuplePayload (ptr x) h items i -∗ tuple_storage h).
  Proof.
    iIntros (Hclosed Hread) "Hstorage".
    destruct (proj1 (read_tuple_exact h x items) Hread) as (d & Hentry & Hkind).
    iDestruct (big_sepM_lookup_acc _ _ _ _ Hentry with "Hstorage") as "[Hrow Hrestore]".
    iEval (rewrite /tuple_memory Hkind) in "Hrow".
    iDestruct "Hrow" as "(Htype & Hsize & Hcells)".
    iDestruct (tuple_cell_at h x items i Hclosed Hread with "Hcells") as "[Hcell Hclose]".
    iSplitL "Htype Hsize Hcell"; first by iFrame.
    iIntros "(Htype & Hsize & Hcell)". iApply "Hrestore". rewrite /tuple_memory Hkind.
    iFrame "Htype Hsize". by iApply "Hclose".
  Qed.

  Context `{!objectsG Σ Id}.
  Variable γ : object_names.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option Id -> iProp Σ.
  Definition tuple_rest h err := (tuple_storage h ∗ rest h err)%I.
  Local Notation runtime := (counted_runtime γ ptr outside tuple_rest).

  Theorem tuple_heap_read fault :
    ⊢ array_heap (tuple_arrays fault) runtime (counted_receiver γ ptr) live address TuplePayload.
  Proof.
    iIntros "!>" (p x h items i Hread) "[-> Hfact] Hw".
    iDestruct "Hw" as (rs) "(Hs & Hcounts & Hstorage & Hrest)".
    iDestruct (store_closed with "Hs") as %Hclosed.
    iDestruct (tuple_fields_at h x items i Hclosed Hread with "Hstorage") as "[$ Hclose]".
    iIntros "Hfields". iSplitL "Hfact"; first by iFrame.
    iExists rs. iFrame "Hs Hcounts Hrest". by iApply "Hclose".
  Qed.
End Heap.
