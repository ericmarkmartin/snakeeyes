From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Length Indexed SequenceStorage ContainerSize.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples MethodExamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck Payload Container Increment ListCells ListTake ListAppend.
From SnakeEyes.Examples.Length Require Import Code Proof Paired PairedDispatch PairedMethod
  PairedMeasure MethodLoan MethodGraph.

Section Spare.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable p t sq base item : loc.
  Variable fn : addr.
  Variable flags k cap : Z.
  Hypothesis list_flag : feature flags (1 ≪ 25) = true.
  Hypothesis spare_room : 2 < cap.
  Local Notation path := (ThroughSequence t sq).
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation held := (root γ 3%nat).
  Local Notation seq items w :=
    (sequence_type γ η receiver_header ListPayload items (Some (Override 7)) w 3%nat).
  Local Notation before := (seq receiver_items before_method).
  Local Notation after := (seq [4%nat;4%nat;3%nat] after_method).
  Local Notation first := (base offset{void*}ₗ 0).
  Local Notation second := (base offset{void*}ₗ 1).
  Local Notation third := (base offset{void*}ₗ 2).

  (* The logical row [4,4] is represented by a repeated pointer.
     The third cell is writable and need not be initialized. *)
  Definition repeated_item :=
    (⌜p.2 ≠ item.2 ∧ item.2 ≠ 0⌝ ∗ first ↦ val_of_loc item ∗ second ↦ val_of_loc item)%I.

  Definition spare_cells :=
    (type_flags t flags ∗ low_count p k ∗ list_size_cell p 2 ∗
      list_capacity p cap ∗ list_items p base ∗ repeated_item ∗ third ↦|void*|)%I.

  Definition appended_cells (size : iProp Σ) :=
    (route_view path p fn ∗ type_flags t flags ∗ low_count p (incremented k) ∗ size ∗
      list_capacity p cap ∗ list_items p base ∗ repeated_item ∗ third ↦ val_of_loc p)%I.

  Definition updated (size : iProp Σ) (w : sequence_state nat) (err : option nat) :=
    (⌜w = after_method ∧ err = None⌝ ∗ appended_cells size)%I.
  Local Notation written := (updated (list_size_cell p 3)).
  Local Notation read := (updated (var_size p 3)).

  Lemma append_spare_once env append :
    append_entries env append -∗ spare_cells -∗ append_once written p path fn append.
  Proof.
    iIntros "Hapi (Hflags & Hlow & Hsize & Hcap & Hitems & Hprefix & Hfree) [Htype Hroute]".
    iPoseProof (wp_PyList_Append_spare env append p t flags p k 2 cap base
      list_flag (conj (Zle_0_nat 2) spare_room)
      with "Hapi Htype Hflags Hlow Hsize Hcap Hitems Hfree") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(%Hv & Htype & Hflags & Hlow & Hsize & Hcap & Hitems & Hnew)".
    iLeft. iSplit; first done. iSplit; first done. by iFrame.
  Qed.

  Lemma successful_method out w :
    matching_method out w -> pending_error out = None -> out = Returned 7 ∧ w = after_method.
  Proof. intros [_ [[-> [-> _]]|[-> _]]]; done. Qed.

  (* The slot returns 7 while the list contains three elements. The
     low word is incremented using CPython's saturating operation.
     The capacity and pointer array are unchanged. *)
  Theorem wp_spare_method client imports size env append :
    fntbl_entry client (impl_client_length size) -∗ route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_entries env append -∗ route_view path p fn -∗ spare_cells -∗
    held -∗ core before_method None -∗ before -∗
    WP call_ptr client p {{ v,
      ⌜matching_method (Returned 7) after_method ∧ val_to_Z v ssize_t = Some 7⌝ ∗
      held ∗ core after_method None ∗ after ∗ appended_cells (list_size_cell p 3) }}.
  Proof.
    iIntros "Hclient Hroute Hfn Hapi Hview Hcells Hx Hw Hseq".
    iPoseProof (append_spare_once with "Hapi Hcells") as "Happ".
    iPoseProof (wp_slot_from_graph γ η written p path fn client imports size append
      with "Hclient Hroute Hfn Hview Happ Hx Hw Hseq") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out w [Hmatch Hv]) "(Hx & Hw & Hseq & [_ %Hclear] & Hcells)".
    destruct (successful_method _ _ Hmatch Hclear) as [-> ->]. by iFrame.
  Qed.

  (* The second client uses the result solely for a sentinel test,
     then reads 3 through the extracted PyList_Size implementation. *)
  Theorem wp_spare_measure client imports size env append payload direct :
    fntbl_entry client (impl_client_list_size_after_len direct size) -∗ route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_entries env append -∗ payload_helpers payload ListItems -∗
    fntbl_entry direct (container_body payload ListItems) -∗
    route_view path p fn -∗ spare_cells -∗ held -∗ core before_method None -∗ before -∗
    WP call_ptr client p {{ v,
      ⌜matching_method (Returned 7) after_method ∧ val_to_Z v ssize_t = Some 3⌝ ∗
      held ∗ core after_method None ∗ after ∗ appended_cells (var_size p 3) }}.
  Proof.
    iIntros "Hclient Hroute Hfn Hapi Hhelpers Hdirect Hview Hcells Hx Hw Hseq".
    iPoseProof (append_spare_once with "Hapi Hcells") as "Happ".
    iPoseProof (wp_measure_from_graph γ η written p path fn read t flags
      client imports size append payload direct list_flag
      with "Hclient Hroute Hfn Hhelpers Hdirect Hview Happ [] [] Hx Hw Hseq") as "H".
    { iIntros "[_ ([Htype Hroute] & Hflags & Hlow & Hsize & Hrest)]".
      iPoseProof (list_size_readonly with "Hsize") as "Hsize".
      iFrame "Htype Hflags Hsize". iIntros "((Htype & Hflags) & Hsize)".
      iSplit; first done. by iFrame. }
    { by iIntros "[[_ %Hbad] _]". }
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out w [Hmatch Hv]) "(Hx & Hw & Hseq & [_ %Hclear] & Hcells)".
    destruct (successful_method _ _ Hmatch Hclear) as [-> ->]. by iFrame.
  Qed.
End Spare.
