From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage TupleView GraphTuple Tracing.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Sequences ProjectionRuns TupleRelation.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Reference Indexed Ternary Stack Array.
From SnakeEyes.Examples.Indexed Require Import Code.
From SnakeEyes.CPython Require Import IndexedCode IndexError IndexBorrow ReferenceCode
  ReferenceCounts Retain IndexRead IndexLoans.
From SnakeEyes.Examples.Length Require Import PairedTuple TupleHeap.

Section Client.
  Context `{!refinedcG Σ}.

  (* A caller that has already proved this index in range does not
     have to supply the error globals or the exception setter. *)
  Lemma wp_tuple_ref_calls client get retain p iv i (Φ : val -> iProp Σ) :
    val_to_Z iv ssize_t = Some i ->
    fntbl_entry client (impl_client_tuple_ref get retain) -∗
    WP call_index get p iv {{ v, WP Call (Val retain) [Val v] {{ Φ }} }} -∗
    WP call_index client p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn H".
    iApply (wp_indexed ssize_t _ _ _ i with "Hfn"); first done.
    iIntros (a b blocks Ha Hb) "Ha Hb".
    rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iApply (wp_wand with "H"). iIntros (value) "Hv". iApply wps_return.
    iFrame "Ha Hv". iExists iv. iFrame. iPureIntro. split; [exact (val_to_Z_length _ _ _ Hi)|done].
  Qed.
End Client.

Section Counted.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option Id -> iProp Σ.
  Variable fault : Id.
  Local Notation model := (tuple_arrays fault).
  Local Notation runtime := (counted_runtime γ ptr outside (tuple_rest ptr rest)).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation address := (λ _ : object_heap Id, ptr).
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable w : sequence_state Id.
  Variable roots : gmultiset Id.
  Local Notation h := (objects w).
  Local Notation behavior i := (projection_behavior (max_int ssize_t) fault x items i w roots).

  Theorem wp_tuple_projection_hit env client get retain helper xinc inc p iv i y :
    val_to_Z iv ssize_t = Some i -> at_index items i = Some y ->
    consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published TuplePayload items) ->
    live h fault -> rooted h roots ->
    tuple_ref_entries env client get retain helper xinc inc -∗ array_checks env -∗
    receiver p x -∗ runtime h None -∗
    WP call_index client p iv {{ v, receiver p x ∗ ⌜behavior i (Returned y)⌝ ∗
      ⌜val_to_loc v = Some (ptr y) ∧ (ptr y).2 ≠ 0⌝ ∗ root γ y ∗ runtime h None }}.
  Proof.
    iIntros (Hi Hhit Hvalid Hrow Hfault Hroots)
      "(Hclient & Hget & Hretain & Hhelper & Hxinc & Hinc) Hchecks Hp Hw".
    iAssert ⌜heap_closed h⌝%I as %Hclosed.
    { iDestruct "Hw" as (rs) "[Hs _]". by iApply (store_closed with "Hs"). }
    have Htuple := projected_tuple_contents x header items w Hvalid Hrow.
    have Hbehavior := projected_runs (max_int ssize_t) fault x header TuplePayload items i w
      Hrow roots Hclosed Hvalid Hroots Hfault.
    rewrite /item_result Hhit in Hbehavior.
    iPoseProof (tuple_heap_read ptr γ outside rest fault) as "#Hheap".
    iPoseProof (array_heap_loans with "Hheap") as "#Hloans".
    iPoseProof (counted_borrows γ ptr outside (tuple_rest ptr rest)) as "#Hcounts".
    iPoseProof (wp_Py_XNewRef runtime owned live address _ _ _ _
      with "Hretain Hhelper Hxinc Hinc Hcounts") as "#Hpromo".
    iApply (wp_tuple_ref_calls _ _ _ _ _ i _ Hi with "Hclient").
    iPoseProof (wp_borrow_at_loan_guarded model runtime receiver owned live address
      TuplePayload env get p iv items x h i Hi Htuple with
      "Hget Hchecks Hloans [] [] Hp Hw") as "H".
    { iIntros (Hbad). congruence. }
    { done. }
    iApply (wp_wand with "H"). iIntros (v) "[Hp H]".
    iDestruct "H" as (out after Hread) "H".
    apply tuple_read_exact in Hread as [-> ->].
    rewrite Hhit. iDestruct "H" as "(%Hborrow & _ & Hw)".
    iPoseProof ("Hpromo" $! v (Some y) h None with "[] Hw") as "H"; first done.
    iApply (wp_wand with "H"). iIntros (value) "(_ & Hout & Hw)".
    iDestruct "Hout" as (addr Hptr) "[-> Hr]". by iFrame.
  Qed.

  Theorem wp_tuple_projection_miss env client get retain helper xinc inc p iv i :
    val_to_Z iv ssize_t = Some i -> at_index items i = None ->
    consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published TuplePayload items) ->
    live h fault -> rooted h roots ->
    tuple_ref_entries env client get retain helper xinc inc -∗ array_checks env -∗
    index_globals runtime TuplePayload env -∗ index_setter model runtime TuplePayload env -∗
    receiver p x -∗ runtime h None -∗
    WP call_index client p iv {{ v, receiver p x ∗ ⌜behavior i (Raised fault)⌝ ∗
      ⌜val_to_loc v = Some NULL_loc⌝ ∗ runtime h (Some fault) }}.
  Proof.
    iIntros (Hi Hmiss Hvalid Hrow Hfault Hroots)
      "Hentries Hchecks Hglobals Hsetter Hp Hw".
    iPoseProof (tuple_heap_read ptr γ outside rest fault) as "#Hheap".
    iPoseProof (wp_paired_tuple γ ptr outside (tuple_rest ptr rest) fault x header items
      w roots env client get retain helper xinc inc p iv i Hi Hvalid Hrow Hfault Hroots with
      "Hentries [$Hchecks $Hheap $Hglobals $Hsetter] Hp Hw") as "H".
    by rewrite /item_result Hmiss.
  Qed.
End Counted.
