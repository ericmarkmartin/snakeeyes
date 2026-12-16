From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed SequenceStorage.
From SnakeEyes.CPython Require Import ReservePool ArrayCopyCounts TupleResult TupleArrayFrame
  TupleAlloc TupleRows TupleRecycle.

Local Open Scope Z_scope.

Section Source.
  Context `{Countable Id, !refinedcG Σ}.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Variable empty : Id.

  (* Both PyList_AsTuple and tupleslice call _PyTuple_FromArray after
     computing their source pointer. Its nonempty path can share this
     proof for a cache hit or a miss serviced by the allocator. *)
  Definition array_entries e a api :=
    (fntbl_entry api (array_body a) ∗
     fntbl_entry (ta_alloc a) (tuple_alloc_body e) ∗
     copy_retain (ta_newref a))%I.

  Lemma array_sources e a api rt w ys :
    ys ≠ [] -> array_entries e a api -∗
    tuple_sources ptr outside reserve effects e a w (length ys) -∗
    fntbl_entry api (array_body a) ∗ tuple_path ptr outside reserve effects empty e a rt w ys.
  Proof.
    iIntros (Hys) "($ & Halloc & Hretain) Hsources".
    rewrite /tuple_path decide_False; last done. iFrame "Halloc Hretain".
    iApply (tuple_supply_from_cache with "Hsources"). destruct ys; [done|simpl; lia].
  Qed.
End Source.
