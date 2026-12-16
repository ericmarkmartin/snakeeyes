From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction
  SequenceStorage SequenceProducts SequenceDispatch Collections.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceProducts.
From SnakeEyes.CAPI Require Import Unary Indexed PointerArray Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRows ListRuntime
  TupleArrayFrame TupleAlloc TupleCollectModel TupleResult ListAsTuple ListSlotArray.

Local Open Scope Z_scope.

Section Conversion.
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
  Implicit Types (w : sequence_world Id) (x y : Id) (xs ys : list Id) (roots : gmultiset Id).

  Variable empty : Id.
  Local Notation owned := (counted_owned γ ptr).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation result := (tuple_result token γ η ptr outside resident reserve effects empty).

  Record conversion_path := ConversionPath {
    cp_source : tuple_source; cp_array : tuple_array; cp_alloc : tuple_allocator; cp_runtime : loc
  }.

  Definition conversion_entries c api w ys :=
    (as_tuple_entries (cp_source c) api ∗
     fntbl_entry (ts_array (cp_source c)) (array_body (cp_array c)) ∗
     tuple_path ptr outside reserve effects empty (cp_alloc c) (cp_array c) (cp_runtime c) w ys)%I.

  (* The array loan keeps the original list row intact through allocation,
     copying and GC registration. No exact-class guard is needed here. *)
  Theorem wp_list_to_tuple_rows c api w y ys :
    storage_contents ListPayload w y = Some ys ->
    conversion_entries c api w ys -∗ runtime w None -∗
    WP call_ptr api (ptr y) {{ result w ys }}.
  Proof.
    iIntros (Hrow) "(Hapi & Harray & Hpath) Hw".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iDestruct (open_list_row _ _ _ _ w y ys Hrow with "Hrows")
      as (h Hy) "(Hpub & Hentry & Hrest)".
    iDestruct (published_live with "Hseq Hpub") as %Hlive.
    iDestruct "Hentry" as (src cap flags Hflag)
      "(Htype & Hflags & (Hsize & Hcap & Hitems) & Hslots)".
    iApply (wp_PyList_AsTuple _ _ _ _ _ _ _ _ Hflag with "Hapi Htype Hflags Hitems Hsize").
    iIntros (iv Hi) "Htype Hflags Hitems Hsize".
    iDestruct (list_slots_readonly with "Hslots") as "[Hsrc Hrestore]".
    iPoseProof (wp_tuple_result token γ η ptr outside resident reserve effects empty
      (cp_alloc c) (cp_array c) (ts_array (cp_source c)) (cp_runtime c)
      w roots pool src 1%Qp ys iv Hi Hr Hlive
      with "Harray Hpath Hseq Hcounts Hupper [Hsrc Hrestore Hpub Htype Hflags Hsize Hcap Hitems Hrest]
            Hreserve") as "Hrun".
    { iFrame "Hsrc". iIntros "Hsrc". iSpecialize ("Hrestore" with "Hsrc").
      iApply (close_list_row _ _ _ _ _ _ _ _ Hy
        with "Hpub [Htype Hflags Hsize Hcap Hitems Hrestore] Hrest").
      iExists src, cap, flags. by iFrame. }
    iApply (wp_wand with "Hrun"). iIntros (v) "Hresult". iSplit; last done.
    by iApply (tuple_result_pointer with "Hresult").
  Qed.

  Variable base : collection_model (sequence_world Id) Id loc.
  Local Notation model := (tuple_collection effects empty base).

  Theorem wp_PyList_AsTuple_storage c api p w y ys :
    storage_contents ListPayload w y = Some ys ->
    conversion_entries c api w ys -∗ receiver p y -∗ runtime w None -∗
    WP call_ptr api p {{ v, receiver p y ∗
      object_post runtime owned (collect_call model ListTuple y w) v }}.
  Proof.
    iIntros (Hy) "Hcode [-> Hy] Hw".
    iPoseProof (wp_list_to_tuple_rows c api w y ys Hy with "Hcode Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hv".
    iSplitL "Hy"; first by iFrame.
    iDestruct (tuple_result_contract with "Hv") as (out after Hstep) "Hresult".
    iExists out, after. iFrame. iPureIntro.
    by apply (proj2 (list_to_tuple_call effects empty base _ _ _ _ _ Hy)).
  Qed.
End Conversion.
