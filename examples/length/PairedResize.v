From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Length Indexed SequenceStorage ContainerSize.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples MethodExamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck Payload Container
  Increment CountWord ListCells ListTake ListAppend ListGrowth ListResizeFrame ListRollback
  ListGrow ListAppendFull.
From SnakeEyes.Examples.Length Require Import Code Proof Paired PairedDispatch PairedMethod
  PairedMeasure MethodLoan MethodGraph.

Section Resize.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable γ : object_names.
  Variable η : gname.
  Variable p t sq base : loc.
  Variable fn : addr.
  Variable flags k : Z.
  Hypothesis list_flag : feature flags (1 ≪ 25) = true.
  Hypothesis count_range : 0 < k ≤ max_int u32.
  Local Notation path := (ThroughSequence t sq).
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation held := (root γ 3%nat).
  Local Notation seq items w :=
    (sequence_type γ η receiver_header ListPayload items (Some (Override 7)) w 3%nat).
  Local Notation before := (seq receiver_items before_method).

  (* R is the allocator's failure resource after reporting the
     exception. K owns the resources of the successful resized array,
     excluding the cell where append must store its retained pointer. *)
  Variable R : iProp Σ.
  Variable K : loc -> iProp Σ.

  Definition full_cells :=
    (type_flags t flags ∗ low_count p k ∗ upper_half p ∗ list_header p base 2 2)%I.

  Definition resize_cells (size : iProp Σ) (_ : sequence_state nat) (err : option nat) : iProp Σ :=
    (route_view path p fn ∗ type_flags t flags ∗ upper_half p ∗
      match err with
      | None => low_count p (incremented k) ∗ size ∗ list_capacity p 8 ∗
          ∃ fresh, list_items p fresh ∗ (fresh offset{void*}ₗ 2) ↦ val_of_loc p ∗ K fresh
      | Some e => ⌜e = 5%nat⌝ ∗ low_count p (rollback_count k) ∗ list_header p base 2 2 ∗ R
      end)%I.
  Local Notation written := (resize_cells (list_size_cell p 3)).
  Local Notation read := (resize_cells (var_size p 3)).

  Lemma append_full_once env e append :
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    full_cells -∗ resized_list e base 2 R K -∗ append_once written p path fn append.
  Proof.
    iIntros "Hapi Hgrow Hrollback (Hflags & Hlo & Hhi & Hheader) Hrequest [Htype Hroute]".
    iPoseProof (wp_PyList_Append_full env e append p t flags p k base 2 R K
      list_flag count_range ltac:(by split)
      with "Hapi Hgrow Hrollback Htype Hflags Hlo Hhi Hheader Hrequest") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Htype & Hflags & Hpost)".
    iDestruct "Hpost" as "[[-> (Hheader & Hlo & Hhi & HR)]|[-> H]]".
    - iRight. iSplit; first done. by iFrame.
    - iLeft. iSplit; first done.
      iDestruct "H" as (fresh) "((Hsize & Hcap & Hitems) & Hcell & Hlo & Hhi & HK)".
      iFrame "Htype Hroute Hflags Hlo Hhi Hsize Hcap". iExists fresh. by iFrame.
  Qed.

  Definition resize_exit (answer : outcome nat -> outcome nat) (size : iProp Σ) v :=
    (∃ out w, ⌜matching_method out w ∧ val_to_Z v ssize_t = Some (abi_length (answer out))⌝ ∗
      held ∗ core w (pending_error out) ∗ seq (method_items out) w ∗
      resize_cells size w (pending_error out))%I.

  Theorem wp_resize_method client imports size env e append :
    fntbl_entry client (impl_client_length size) -∗ route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    route_view path p fn -∗ full_cells -∗ resized_list e base 2 R K -∗
    held -∗ core before_method None -∗ before -∗
    WP call_ptr client p {{ resize_exit id (list_size_cell p 3) }}.
  Proof.
    iIntros "Hclient Hroute Hfn Hapi Hgrow Hrollback Hview Hcells Hrequest Hx Hw Hseq".
    iPoseProof (append_full_once with "Hapi Hgrow Hrollback Hcells Hrequest") as "Happ".
    by iApply (wp_slot_from_graph γ η written p path fn client imports size append
      with "Hclient Hroute Hfn Hview Happ Hx Hw Hseq").
  Qed.

  Theorem wp_resize_measure client imports size env e append payload direct :
    fntbl_entry client (impl_client_list_size_after_len direct size) -∗ route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    payload_helpers payload ListItems -∗ fntbl_entry direct (container_body payload ListItems) -∗
    route_view path p fn -∗ full_cells -∗ resized_list e base 2 R K -∗
    held -∗ core before_method None -∗ before -∗
    WP call_ptr client p {{ resize_exit following_length (var_size p 3) }}.
  Proof.
    iIntros "Hclient Hroute Hfn Hapi Hgrow Hrollback Hhelpers Hdirect
      Hview Hcells Hrequest Hx Hw Hseq".
    iPoseProof (append_full_once with "Hapi Hgrow Hrollback Hcells Hrequest") as "Happ".
    iApply (wp_measure_from_graph γ η written p path fn read t flags
      client imports size append payload direct list_flag
      with "Hclient Hroute Hfn Hhelpers Hdirect Hview Happ [] [] Hx Hw Hseq").
    - iIntros "([Htype Hroute] & Hflags & Hhi & Hlo & Hsize & Hrest)".
      iPoseProof (list_size_readonly with "Hsize") as "Hsize".
      iFrame "Htype Hflags Hsize". iIntros "((Htype & Hflags) & Hsize)". by iFrame.
    - by iIntros "$".
  Qed.
End Resize.
