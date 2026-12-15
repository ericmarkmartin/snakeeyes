From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Memory Indexed ContainerSize SequenceStorage CheckGraph.
From SnakeEyes.Iris Require Import Contract Ownership RootList Size.
From SnakeEyes.Palladium Require Import Language Sequences Resources Length Initialization
  Examples MethodExamples.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReservePool
  ReserveHeap SizeDispatch SequenceCheck Payload Container Increment ListCells ListTake ListAppend
  ListResizeFrame ListRollback ListGrow MemoryGC ListGet ListServices.
From SnakeEyes.Examples.Length Require Import Code PairedDispatch PairedMeasure PairedBlock PairedIndex.

Section Services.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.

  Local Notation held γ := (root γ 3%nat).
  Local Notation core γ η :=
    (graph_runtime objects γ id (sequence_extra 5%nat γ η) before_method None).
  Local Notation row γ η := (sequence_type γ η receiver_header ListPayload
    receiver_items (Some (Override 7)) before_method 3%nat).

  (* The abstract graph does not have to be supplied by the C caller.
     Start it at the same receiver, with the method installed. *)
  Lemma bootstrap_method :
    ⊢ |==> ∃ γ η, held γ ∗ core γ η ∗ row γ η.
  Proof.
    iMod (bootstrap_sequence 5%nat (starting_heap ListPayload) 3%nat receiver_header
      ListPayload receiver_items Σ) as (γ η) "(Hroots & Hw & Henv)".
    - by apply check_closed_exact.
    - done.
    - by apply check_live_exact.
    - iModIntro. iExists γ, η.
      iEval (rewrite /list_roots big_sepL_singleton) in "Hroots".
      iEval (rewrite /evidence /initial big_sepL_singleton /=) in "Henv".
      iDestruct "Henv" as "[Hrow _]". iFrame "Hroots". iSplitL "Hw"; first done.
      by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable thread interp cls mt : loc.
  Variable w : reserve_world.
  Variable p t sq base item : loc.
  Variable fn : addr.
  Variable flags k : Z.
  Hypothesis list_flag : feature flags (1 ≪ 25) = true.
  Hypothesis count_range : 0 < k ≤ max_int u32.

  Local Notation path := (ThroughSequence t sq).
  Local Notation success := (reserve_heap o c d thread interp cls mt w None).
  Local Notation failure := (recovered o c d thread interp cls mt w).

  (* The same runtime supplies PyMem_Realloc and PyErr_NoMemory.
     The allocator callback and the initial heap shape remain premises. *)
  Definition method_setup size : iProp Σ :=
    (∃ imports env e append,
      route_code path imports size ∗
      fntbl_entry (fn_loc fn) (impl_client_append_box_length append) ∗
      append_entries env append ∗ grow_entries env e ∗ rollback_entries e k ∗
      list_services token o c d e ∗ success ∗ route_view path p fn ∗
      full_array token p t base item flags k)%I.

  Local Ltac prepare_services :=
    iDestruct "Hsetup" as (imports env e append)
      "(Hroute & Hfn & Hapi & Hgrow & Hrollback & Hservices & Hpool & Hview & Harray)";
    iDestruct (list_services_ready with "Hservices Hpool") as "[Hmem HK]";
    iMod bootstrap_method as (γ η) "(Hx & Hw & Hseq)".

  Local Ltac return_services γ η :=
    iApply (wp_wand with "H"); iIntros (v) "H"; iExists γ, η; done.

  Local Notation post γ η :=
    (block_exit token γ η p t sq base item fn flags k failure success).

  Theorem wp_reserved_method client size :
    fntbl_entry client (impl_client_length size) -∗ method_setup size -∗
    WP call_ptr client p {{ v, ∃ γ η, post γ η id (list_size_cell p 3) v }}.
  Proof.
    iIntros "Hclient Hsetup". prepare_services.
    iPoseProof (wp_allocated_method token γ η p t sq base item fn flags k
      list_flag count_range failure success
      with "Hclient Hroute Hfn Hapi Hgrow Hrollback Hmem HK Hview Harray Hx Hw Hseq") as "H".
    return_services γ η.
  Qed.

  Theorem wp_reserved_measure client size payload direct :
    fntbl_entry client (impl_client_list_size_after_len direct size) -∗
    payload_helpers payload ListItems -∗ fntbl_entry direct (container_body payload ListItems) -∗
    method_setup size -∗
    WP call_ptr client p {{ v, ∃ γ η, post γ η following_length (var_size p 3) v }}.
  Proof.
    iIntros "Hclient Hhelpers Hdirect Hsetup". prepare_services.
    iPoseProof (wp_allocated_measure token γ η p t sq base item fn flags k
      list_flag count_range failure success
      with "Hclient Hroute Hfn Hapi Hgrow Hrollback Hmem HK Hhelpers Hdirect
        Hview Harray Hx Hw Hseq") as "H".
    return_services γ η.
  Qed.

  Theorem wp_reserved_item client size payload get :
    fntbl_entry client (impl_client_item_after_len get size) -∗ list_get_entries payload get -∗
    method_setup size -∗
    WP call_ptr client p {{ v, ∃ γ η,
      indexed_exit token γ η p t sq base item fn flags k failure success v }}.
  Proof.
    iIntros "Hclient Hget Hsetup". prepare_services.
    iPoseProof (wp_allocated_item token γ η p t sq base item fn flags k
      list_flag count_range failure success
      with "Hclient Hroute Hfn Hapi Hgrow Hrollback Hmem HK Hget Hview Harray Hx Hw Hseq") as "H".
    return_services γ η.
  Qed.
End Services.
