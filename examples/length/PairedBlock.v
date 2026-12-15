From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Length Indexed SequenceStorage ContainerSize Memory.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples MethodExamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Memory.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck Payload Container
  Increment CountWord ListCells ListTake ListAppend ListGrowth ListResizeFrame ListRollback
  ListGrow ListAppendFull MemoryGC ListSlots ListReallocApi.
From SnakeEyes.Examples.Length Require Import Code Proof Paired PairedDispatch PairedMethod
  PairedMeasure MethodLoan MethodGraph PairedResize.

Section Allocation.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable p t sq base item : loc.
  Variable fn : addr.
  Variable flags k : Z.
  Hypothesis list_flag : feature flags (1 ≪ 25) = true.
  Hypothesis count_range : 0 < k ≤ max_int u32.
  Variable R S : iProp Σ.
  Local Notation path := (ThroughSequence t sq).
  Local Notation core := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation held := (root γ 3%nat).
  Local Notation seq items w :=
    (sequence_type γ η receiver_header ListPayload items (Some (Override 7)) w 3%nat).
  Local Notation old := (list_slots token base [item;item] 2).
  Local Notation resized fresh := (list_slots token fresh [item;item;p] 8).

  Definition full_array :=
    (⌜p.2 ≠ item.2 ∧ item.2 ≠ 0⌝ ∗ full_cells p t base flags k ∗ old)%I.
  Local Notation failure := (old ∗ R)%I.
  Local Notation finish :=
    (λ fresh, ((fresh offset{void*}ₗ 2) ↦ val_of_loc p -∗ resized fresh ∗ S)%I).

  (* On success the block can be in place or moved. It contains
     the two original pointers and the inserted self-reference. *)
  Definition block_resources (size : iProp Σ) (out : outcome nat) (w : sequence_state nat) : iProp Σ :=
    (held ∗ core w (pending_error out) ∗ seq (method_items out) w ∗
      ⌜p.2 ≠ item.2 ∧ item.2 ≠ 0⌝ ∗ route_view path p fn ∗ type_flags t flags ∗ upper_half p ∗
      match out with
      | Returned _ => low_count p (incremented k) ∗ size ∗ list_capacity p 8 ∗
          ∃ fresh, list_items p fresh ∗ resized fresh ∗ S
      | Raised _ => low_count p (rollback_count k) ∗ list_header p base 2 2 ∗ old ∗ R
      end)%I.

  Definition block_exit (answer : outcome nat -> outcome nat) (size : iProp Σ) v : iProp Σ :=
    (∃ out w, ⌜matching_method out w ∧ val_to_Z v ssize_t = Some (abi_length (answer out))⌝ ∗
      block_resources size out w)%I.

  Lemma close_resize answer size v :
    p.2 ≠ item.2 ∧ item.2 ≠ 0 ->
    resize_exit γ η p t sq base fn flags k failure finish answer size v -∗
    block_exit answer size v.
  Proof.
    iIntros (Hitem) "H".
    iDestruct "H" as (out w Hresult) "(Hx & Hw & Hseq & Hview & Hflags & Hhi & H)".
    iExists out,w. iFrame "Hx Hw Hseq Hview Hflags Hhi". iSplit; first done. iSplit; first done.
    destruct out as [z|error].
    - iDestruct "H" as "($ & $ & $ & H)".
      iDestruct "H" as (fresh) "(Hitems & Hcell & Hfinish)".
      iExists fresh. iFrame "Hitems". by iApply "Hfinish".
    - by iDestruct "H" as "[_ $]".
  Qed.

  Lemma wp_allocated_entry imports size env e append :
    route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) -∗ (resize_report e R ∧ S) -∗
    route_view path p fn -∗ full_array -∗
    held -∗ core before_method None -∗ seq receiver_items before_method -∗
    WP call_ptr size p {{ block_exit id (list_size_cell p 3) }}.
  Proof.
    iIntros "Hroute Hfn Hapi Hgrow Hrollback Hrealloc HK Hview (%Hitem & Hcells & Hold) Hx Hw Hseq".
    iPoseProof (resized_list_from_memory token e base 2 [item;item] p R S eq_refl ltac:(by split)
      with "Hrealloc Hold HK") as "Hrequest".
    iPoseProof (append_full_once p t sq base fn flags k list_flag count_range failure finish
      with "Hapi Hgrow Hrollback Hcells Hrequest") as "Happ".
    iPoseProof (append_once_graph with "Hx Hw Hseq Happ") as "Happ".
    iPoseProof (wp_entry_from_append with "Hroute Hfn Hview Happ") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". iApply close_resize; first done.
    iDestruct "H" as "[[%Hv H]|[%Hv H]]".
    - iExists (Returned 7), after_method. iSplit.
      + iPureIntro. split; [apply append_success_trace|done].
      + by iApply (return_graph _ _ _ _ _ append_success_trace with "H").
    - iExists (Raised 5%nat), before_method. iSplit.
      + iPureIntro. split; [apply append_failure_trace|done].
      + by iApply (return_graph _ _ _ _ _ append_failure_trace with "H").
  Qed.

  Theorem wp_allocated_method client imports size env e append :
    fntbl_entry client (impl_client_length size) -∗ route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) -∗ (resize_report e R ∧ S) -∗
    route_view path p fn -∗ full_array -∗
    held -∗ core before_method None -∗ seq receiver_items before_method -∗
    WP call_ptr client p {{ block_exit id (list_size_cell p 3) }}.
  Proof.
    iIntros "Hclient Hroute Hfn Hapi Hgrow Hrollback Hrealloc HK Hview Harray Hx Hw Hseq".
    iApply (wp_client_length with "Hclient").
    by iApply (wp_allocated_entry with "Hroute Hfn Hapi Hgrow Hrollback Hrealloc HK Hview Harray Hx Hw Hseq").
  Qed.

  Theorem wp_allocated_measure client imports size env e append payload direct :
    fntbl_entry client (impl_client_list_size_after_len direct size) -∗ route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) -∗ (resize_report e R ∧ S) -∗
    payload_helpers payload ListItems -∗ fntbl_entry direct (container_body payload ListItems) -∗
    route_view path p fn -∗ full_array -∗
    held -∗ core before_method None -∗ seq receiver_items before_method -∗
    WP call_ptr client p {{ block_exit following_length (var_size p 3) }}.
  Proof.
    iIntros "Hclient Hroute Hfn Hapi Hgrow Hrollback Hrealloc HK Hhelpers Hdirect
      Hview (%Hitem & Hcells & Hold) Hx Hw Hseq".
    iPoseProof (resized_list_from_memory token e base 2 [item;item] p R S eq_refl ltac:(by split)
      with "Hrealloc Hold HK") as "Hrequest".
    iPoseProof (wp_resize_measure γ η p t sq base fn flags k list_flag count_range
      failure finish client imports size env e append payload direct
      with "Hclient Hroute Hfn Hapi Hgrow Hrollback Hhelpers Hdirect
        Hview Hcells Hrequest Hx Hw Hseq") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H". by iApply close_resize.
  Qed.
End Allocation.
