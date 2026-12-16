From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage TupleView GraphTuple Tracing.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Sequences ProjectionRuns TupleRelation.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Reference Indexed.
From SnakeEyes.Examples.Indexed Require Import Code.
From SnakeEyes.CPython Require Import IndexedCode IndexError IndexBorrow ReferenceCode
  ReferenceCounts ReferenceClients.

(* The two programs share the pre-collection graph, signed index and
   result relation. The optional Palladium sweep uses an explicitly
   chosen set of outside roots, independent of CPython's physical
   count representation. *)
Section Pair.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option Id -> iProp Σ.
  Variable fault : Id.
  Local Notation model := (tuple_arrays fault).
  Local Notation runtime := (counted_runtime γ ptr outside rest).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation address := (λ _ : object_heap Id, ptr).

  Definition tuple_ref_entries env client get retain helper xinc inc : iProp Σ :=
    (fntbl_entry client (impl_client_tuple_ref get retain) ∗
      fntbl_entry get (borrow_body TuplePayload env) ∗
      fntbl_entry retain (impl_Py_XNewRef helper) ∗
      fntbl_entry helper (impl__Py_XNewRef xinc) ∗
      fntbl_entry xinc (impl_Py_XINCREF inc) ∗
      fntbl_entry inc impl_Py_INCREF)%I.

  Variable x : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable w : sequence_state Id.
  Variable roots : gmultiset Id.
  Local Notation h := (objects w).
  Local Notation behavior i := (projection_behavior (max_int ssize_t) fault x items i w roots).
  Local Notation answer i := (item_result fault items i).
  Local Notation deps := (index_dependencies model runtime receiver live address TuplePayload).

  Lemma wp_paired_tuple env client get retain helper xinc inc p iv i :
    val_to_Z iv ssize_t = Some i ->
    consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published TuplePayload items) ->
    live h fault -> rooted h roots ->
    tuple_ref_entries env client get retain helper xinc inc -∗ deps env -∗
    receiver p x -∗ runtime h None -∗
    WP call_index client p iv {{ v, receiver p x ∗ ⌜behavior i (answer i)⌝ ∗
      new_ref_result runtime owned (answer i) h v }}.
  Proof.
    iIntros (Hi Hvalid Hrow Hfault Hroots)
      "(Hclient & Hget & Hretain & Hhelper & Hxinc & Hinc) Hdeps Hp Hw".
    iAssert ⌜heap_closed h⌝%I as %Hclosed.
    { iDestruct "Hw" as (rs) "[Hs _]". by iApply (store_closed with "Hs"). }
    have Hitems := projected_tuple_contents x header items w Hvalid Hrow.
    iPoseProof (wp_counted_tuple_ref γ ptr outside rest model env client get retain
      helper xinc inc p iv i x h items Hi Hitems with
      "Hclient Hget Hdeps Hretain Hhelper Hxinc Hinc Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]".
    iDestruct "H" as (out after Hread) "Hresult".
    apply (tuple_projection_exact (max_int ssize_t) fault x header items w Hvalid Hrow
      roots i out after Hclosed Hroots Hfault) in Hread as [Hrun ->].
    have Hout : out = answer i := proj1 Hrun. subst out. by iFrame.
  Qed.
End Pair.
