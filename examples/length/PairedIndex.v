From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Length Indexed SequenceStorage ContainerSize Memory.
From SnakeEyes.Iris Require Import Contract Ownership Size.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples MethodExamples MethodItemTrace.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Memory.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck Payload Container
  Increment CountWord ListCells ListTake ListAppend ListGrowth ListResizeFrame ListRollback
  ListGrow ListAppendFull MemoryGC ListSlots ListReallocApi ListGet.
From SnakeEyes.Examples.Length Require Import Code Proof Paired PairedDispatch PairedMethod
  PairedMeasure MethodLoan PairedBlock.

Local Notation limit := (max_int ssize_t).

(* A method returning seven appends its receiver to a two-element list.
   At the subsequent index operation the fresh block is authoritative. *)
Definition picked (out : outcome nat) : api_result nat nat :=
  match out with Returned _ => Returned 3%nat | Raised e => Raised e end.

Definition borrowed_result (p : loc) (out : outcome nat) :=
  match out with Returned _ => val_of_loc p | Raised _ => val_of_loc NULL_loc end.

Section IndexRead.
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

  (* The wrapper owns the receiver root on both exits. Reading a
     borrowed slot does not add another root or increment its count. *)
  Definition indexed_exit v : iProp Σ :=
    (∃ out w, ⌜matching_method out w ∧ method_item_run limit (picked out) w ∧
      v = borrowed_result p out⌝ ∗
      block_resources token γ η p t sq base item fn flags k R S (list_size_cell p 3) out w)%I.

  Theorem wp_allocated_item client imports size env e append payload get :
    fntbl_entry client (impl_client_item_after_len get size) -∗ route_code path imports size -∗
    fntbl_entry (fn_loc fn) (impl_client_append_box_length append) -∗
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) -∗ (resize_report e R ∧ S) -∗
    list_get_entries payload get -∗ route_view path p fn -∗ full_array token p t base item flags k -∗
    held -∗ core before_method None -∗ seq receiver_items before_method -∗
    WP call_ptr client p {{ indexed_exit }}.
  Proof.
    iIntros "Hclient Hroute Hfn Hapi Hgrow Hrollback Hrealloc HK Hget Hview Harray Hx Hw Hseq".
    iApply (wp_client_item_after_len (E := nat) with "Hclient").
    iPoseProof (wp_allocated_entry token γ η p t sq base item fn flags k list_flag count_range R S
      with "Hroute Hfn Hapi Hgrow Hrollback Hrealloc HK Hview Harray Hx Hw Hseq") as "H".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct "H" as (out w [Hmatch Hv]) "Hresources".
    destruct Hmatch as [_ [[-> [-> _]]|[-> [-> _]]]].
    - iExists (checked_length limit 5%nat 7). iSplit; first done.
      iDestruct "Hresources" as "(Hx & Hw & Hseq & %Hdistinct & [Htype Hview] & Hflags &
        Hhi & Hlo & Hsize & Hcap & H)".
      iDestruct "H" as (fresh) "(Hitems & Hslots & HS)".
      iPoseProof (wp_PyList_GetItem_hit token payload get p t flags fresh [item;item;p]
        3 8 (i2v 2 ssize_t) 2 p list_flag eq_refl eq_refl ltac:(done) eq_refl
        with "Hget Htype Hflags [Hsize Hcap Hitems] Hslots") as "H"; first by iFrame.
      iApply (wp_wand with "H"). iIntros (q) "(-> & Htype & Hflags & (Hsize & Hcap & Hitems) & Hslots)".
      iExists (Returned 7), after_method. iSplit.
      + iPureIntro. split; first apply append_success_trace. split; last done.
        by apply item_append_success.
      + iFrame "Hx Hw Hseq Htype Hview Hflags Hhi Hlo Hsize Hcap". iSplit; first done.
        iExists fresh. by iFrame.
    - iExists (Raised 5%nat). iSplit; first done.
      iExists (Raised 5%nat), before_method. iSplit; last done.
      iPureIntro. split; first apply append_failure_trace. split; [apply item_append_failure|done].
  Qed.
End IndexRead.
