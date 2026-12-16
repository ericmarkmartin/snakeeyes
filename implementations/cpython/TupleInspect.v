From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage Result Construction
  SequenceProducts ContainerSize.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed Array Reference.
From SnakeEyes.CPython Require Import ReferenceCounts ReservePool ListRuntime SequenceCheck
  IndexError IndexReadApi Container TupleCollectModel TupleCommit TupleResult TupleRows
  TupleListApi TupleClients TupleReadLoans TupleReadApi TupleReadClients TupleSizeApi.
From SnakeEyes.Examples.Indexed Require Import Code.
Require SnakeEyes.Examples.Collections.Code.

Local Open Scope Z_scope.

Record tuple_inspection := TupleInspection {
  inspect_payload : payload_symbols;
  inspect_index : index_symbols;
  inspect_size : loc;
  inspect_get : loc;
  inspect_retain : loc;
  inspect_size_client : loc;
  inspect_ref_client : loc
}.

Section Inspection.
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
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation reader := (tuple_reader γ η ptr resident).
  Local Notation row := (tuple_row γ η ptr effects).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation header := (fresh_header effects TuplePayload).
  Implicit Types (x y : Id) (w : sequence_world Id) (ys : list Id).

  Definition inspection_code e : iProp Σ :=
    (payload_helpers (inspect_payload e) TupleItems ∗
      fntbl_entry (inspect_size e) (container_body (inspect_payload e) TupleItems) ∗
      fntbl_entry (inspect_size_client e) (container_client TupleItems (inspect_size e)) ∗
      fntbl_entry (inspect_ref_client e)
        (impl_client_tuple_ref (inspect_get e) (inspect_retain e)) ∗
      read_entries TupleBorrow (inspect_index e) (inspect_get e) ∗
      tuple_promotion (inspect_retain e))%I.

  (* The calls below are separate generated C wrappers. Their sequential
     composition reuses all the receiver resources returned by the first. *)
  Theorem wp_tuple_inspect e q h ys flags p iv x w i y :
    val_to_Z iv ssize_t = Some i -> at_index ys i = Some y ->
    inspection_code e -∗ reader q h ys flags p x -∗ runtime w None -∗
    WP call_ptr (inspect_size_client e) p {{ size,
      ⌜val_to_Z size ssize_t = Some (Z.of_nat (length ys))⌝ ∗
      WP call_index (inspect_ref_client e) p iv {{ v, reader q h ys flags p x ∗
        ⌜val_to_loc v = Some (ptr y) ∧ (ptr y).2 ≠ 0⌝ ∗ root γ y ∗ runtime w None }} }}.
  Proof.
    iIntros (Hi Hhit) "(Hhelpers & Hsize & Hmeasure & Hclient & Hread & Hretain) Hp Hw".
    iPoseProof (wp_client_tuple_size token γ η ptr outside resident reserve q h ys flags
      (inspect_payload e) (inspect_size e) (inspect_size_client e) p x w
      with "Hhelpers Hsize Hmeasure Hp Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "($ & Hp & Hw)".
    by iApply (wp_client_tuple_ref_hit token γ η ptr outside resident reserve effects q h ys flags
      (inspect_index e) (inspect_ref_client e) (inspect_get e) (inspect_retain e)
      p iv x w i y Hi Hhit with "Hclient Hread Hretain Hp Hw").
  Qed.

  Theorem wp_fresh_tuple_inspect e ys flags iv x w i y :
    val_to_Z iv ssize_t = Some i -> at_index ys i = Some y ->
    feature flags (1 ≪ 26) = true -> ¬ resident x ->
    inspection_code e -∗ type_flags (ptr cls) flags -∗ row x ys -∗ root γ x -∗ runtime w None -∗
    WP call_ptr (inspect_size_client e) (ptr x) {{ size,
      ⌜val_to_Z size ssize_t = Some (Z.of_nat (length ys))⌝ ∗
      WP call_index (inspect_ref_client e) (ptr x) iv {{ v,
        ⌜val_to_loc v = Some (ptr y) ∧ (ptr y).2 ≠ 0⌝ ∗ type_flags (ptr cls) flags ∗
        row x ys ∗ root γ x ∗ root γ y ∗ runtime w None }} }}.
  Proof.
    iIntros (Hi Hhit Hflags Hnr) "Hcode Hflags Hrow Hroot Hw".
    iAssert (reader 1 header ys flags (ptr x) x) with "[Hflags Hrow Hroot]" as "Hreader".
    { rewrite -(fresh_tuple_reader _ _ _ _ _ _ _ _ _ Hflags).
      iFrame "Hrow Hflags". iSplit; first done. by iLeft. }
    iPoseProof (wp_tuple_inspect e 1 header ys flags (ptr x) iv x w i y Hi Hhit
      with "Hcode Hreader Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (size) "[$ Hrun]".
    iApply (wp_wand with "Hrun"). iIntros (v) "(Hreader & $ & $ & $)".
    iEval (rewrite -(fresh_tuple_reader _ _ _ _ _ _ _ _ _ Hflags)) in "Hreader".
    iDestruct "Hreader" as "([_ [Hroot|%Hr]] & Hrow & Hflags)"; last contradiction.
    by iFrame.
  Qed.

  Definition tuple_inspected e ys flags (iv : val) w y (out : val) :=
    ((⌜out = val_of_loc NULL_loc⌝ ∗ type_flags (ptr cls) flags ∗
      ∃ err, ⌜on_build_error effects AllocationFailed w err w⌝ ∗ runtime w (Some err)) ∨
     (∃ x, ⌜out = val_of_loc (ptr x) ∧ new_tuple_at effects w x⌝ ∗
       WP call_ptr (inspect_size_client e) (ptr x) {{ size,
        ⌜val_to_Z size ssize_t = Some (Z.of_nat (length ys))⌝ ∗
        WP call_index (inspect_ref_client e) (ptr x) iv {{ v,
         ⌜val_to_loc v = Some (ptr y) ∧ (ptr y).2 ≠ 0⌝ ∗ type_flags (ptr cls) flags ∗
         row x ys ∗ root γ x ∗ root γ y ∗ runtime (copied effects w TuplePayload x ys) None }} }}))%I.

  (* Preserve the source even when it occurs among the elements. A
     fresh tuple cannot be a pre-existing resident, so both the tuple's
     root and the newly promoted item's root are returned on success. *)
  Theorem wp_copy_then_inspect empty c client api e ys flags p iv source w i y :
    storage_contents ListPayload w source = Some ys ->
    val_to_Z iv ssize_t = Some i -> at_index ys i = Some y -> feature flags (1 ≪ 26) = true ->
    fntbl_entry client (SnakeEyes.Examples.Collections.Code.impl_client_list_tuple api) -∗
    conversion_entries ptr outside reserve effects empty c api w ys -∗
    inspection_code e -∗ type_flags (ptr cls) flags -∗ receiver p source -∗ runtime w None -∗
    WP call_ptr client p {{ out, receiver p source ∗ tuple_inspected e ys flags iv w y out }}.
  Proof.
    iIntros (Hsource Hi Hhit Hflags) "Hclient Hcopy Hinspect Hflags Hp Hw".
    have Hys : ys ≠ [] by intros ->; rewrite /at_index in Hhit;
      destruct (i <? 0), (Z.to_nat i); discriminate.
    iAssert (⌜residents_live resident w⌝)%I as %Hr.
    { by iDestruct "Hw" as "(%roots & %pool & $ & _)". }
    iPoseProof (wp_client_list_tuple_rows token γ η ptr outside resident reserve effects empty
      c client api p w source ys Hsource with "Hclient Hcopy Hp Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (out) "[$ Hout]".
    iEval (rewrite /tuple_result decide_False //) in "Hout".
    iDestruct "Hout" as "[[-> Herr]|Hok]".
    - iLeft. iFrame "Hflags Herr". done.
    - iDestruct "Hok" as (x [-> Hx]) "(Hrow & Hroot & Hw)".
      have Hnr : ¬ resident x.
      { intros Hresident. destruct (Hr _ Hresident) as (r & Hr').
        rewrite /object_at (proj1 Hx) in Hr'. discriminate. }
      iRight. iExists x. iSplit; first done.
      by iApply (wp_fresh_tuple_inspect e ys flags iv x _ i y Hi Hhit Hflags Hnr
        with "Hinspect Hflags Hrow Hroot Hw").
  Qed.
End Inspection.
