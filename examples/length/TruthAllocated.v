From iris.base_logic.lib Require Import ghost_map.
From SnakeEyes.Runtime Require Import Result Truth Memory Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership Size.
From SnakeEyes.Palladium Require Import Language Sequences Length Examples MethodExamples TruthAppend.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import NoMemoryGuard GCTrackFrame ReserveState ReservePool ReserveHeap
  SizeDispatch SequenceCheck Increment CountWord ListCells ListTake ListAppend ListGrowth
  ListResizeFrame ListRollback ListGrow ListSlots ListAllocated ListServices TruthDispatch.
From SnakeEyes.Examples.Length Require Import PairedDispatch MethodLoan PairedServices PairedTruth
  TruthFields TruthCallback.

(* A concrete self-append service. The two prefix pointers coincide.
   Spare capacity rules out failure and movement. At capacity two
   the allocator may move the list's array or fail. *)
Section Allocation.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable thread interp cls mt : loc.
  Variable pool : reserve_world.
  Variable p t base item : loc.
  Variable flags k cap : Z.
  Variable sqtable : loc.
  Variable sq : addr.
  Local Notation path := (ThroughSequence t sqtable).
  Local Notation success := (reserve_heap o c d thread interp cls mt pool None).
  Local Notation failure := (recovered o c d thread interp cls mt pool).
  Local Notation previous := (list_slots token base [item;item] cap).
  Local Notation changed := (after_capacity 2 cap).

  Definition truth_initial :=
    (⌜p.2 ≠ item.2 ∧ item.2 ≠ 0⌝ ∗ type_flags t flags ∗ low_count p k ∗ upper_half p ∗
      list_header p base 2 cap ∗ previous ∗ success)%I.

  Definition truth_array (err : option nat) : iProp Σ :=
    (⌜p.2 ≠ item.2 ∧ item.2 ≠ 0⌝ ∗ type_flags t flags ∗ upper_half p ∗
      match err with
      | None => low_count p (incremented k) ∗ success ∗
          ∃ fresh, ⌜2 < cap -> fresh = base⌝ ∗
            list_header p fresh 3 changed ∗ list_slots token fresh [item;item;p] changed
      | Some e => ⌜e = 5%nat ∧ cap = 2⌝ ∗ low_count p (rollback_count k) ∗
          list_header p base 2 cap ∗ previous ∗ failure
      end)%I.

  Definition returned_array (_ : sequence_state nat) err :=
    (route_view path p sq ∗ truth_array err)%I.

  Lemma append_truth_once env e append :
    feature flags (1 ≪ 25) = true -> 0 < k ≤ max_int u32 ->
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    list_services token o c d e -∗ truth_initial -∗ append_once returned_array p path sq append.
  Proof.
    iIntros (Hflags Hk) "Happend Hgrow Hrollback Hservices
      (%Hitem & Hflags & Hlo & Hhi & Hheader & Hslots & Hpool) [Htype Hsq]".
    iPoseProof (wp_PyList_Append_reserved token o c d thread interp cls mt env e append
      p t flags p k base [item;item] 2 cap pool Hflags Hk ltac:(by split) eq_refl
      with "Happend Hgrow Hrollback Hservices Hpool Htype Hflags Hlo Hhi Hheader Hslots") as "H".
    iApply (wp_wand with "H"). iIntros (v) "(Htype & Hflags & Hhi & H)".
    iDestruct "H" as "[[%Herr Hrollback]|[-> Hok]]".
    - destruct Herr as [-> Hcap]. iRight. iSplit; first done.
      iDestruct "Hrollback" as "(Hlo & Hheader & Hslots & Hpool)". by iFrame.
    - iLeft. iSplit; first done. iDestruct "Hok" as "[Hlo Hnew]".
      iDestruct "Hnew" as (fresh Hstable) "(Hheader & Hslots & Hpool)".
      by iFrame.
  Qed.
End Allocation.

Section Linked.
  Context `{!refinedcG Σ, !objectsG Σ nat, !ghost_mapG Σ nat (sequence_entry nat)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable thread interp cls mt : loc.
  Variable pool : reserve_world.
  Variable p t base item : loc.
  Variable flags k cap : Z.
  Variable syms : truth_symbols.
  Variable tables : table_kind -> loc.
  Variable nb : addr.
  Variable mp : option addr.
  Variable sq : addr.
  Local Notation view := (truth_fields syms p t tables (test_targets nb mp sq)).
  Local Notation array := (truth_array token o c d thread interp cls mt pool p t base item flags k cap).
  Local Notation core γ η := (graph_runtime objects γ id (sequence_extra 5%nat γ η)).
  Local Notation row γ η items w :=
    (sequence_type γ η receiver_header ListPayload items (Some (Override 7)) w 3%nat).
  Local Notation trace op := (append_test_run (max_int ssize_t) op).

  Definition truth_exit op v :=
    (view ∗ ∃ γ η, root γ 3%nat ∗
      ((⌜trace op (Returned false) after_method ∧ val_to_Z v i32 = Some (truth_int op false)⌝ ∗
        core γ η after_method None ∗ row γ η [4%nat;4%nat;3%nat] after_method ∗ array None) ∨
       (⌜trace op (Raised 5%nat) before_method ∧ val_to_Z v i32 = Some (-1)⌝ ∗
        core γ η before_method (Some 5%nat) ∗ row γ η receiver_items before_method ∗
        array (Some 5%nat))))%I.

  Theorem wp_reserved_truth_via op api client append env e :
    ordinary_pointer syms p -> feature flags (1 ≪ 25) = true -> 0 < k ≤ max_int u32 ->
    truth_relay (E := nat) p op api client -∗ direct_entries syms nb api append -∗ view -∗
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    list_services token o c d e -∗ truth_initial token o c d thread interp cls mt pool p t base item flags k cap -∗
    WP call_ptr client p {{ truth_exit op }}.
  Proof.
    iIntros (Hordinary Hflag Hk) "Hrelay Hclient Hview Happ Hgrow Hrollback Hservices Hcells".
    iPoseProof (append_truth_once token o c d thread interp cls mt pool p t base item flags k cap
      (tables SequenceTable) sq env e append Hflag Hk
      with "Happ Hgrow Hrollback Hservices Hcells") as "Happend".
    iMod bootstrap_method as (γ η) "(Hx & Hw & Hseq)".
    iPoseProof (wp_truth_from_graph_via syms p t tables nb mp sq _ Hordinary γ η op api
      client append with "Hrelay Hclient Hview Happend Hx Hw Hseq") as "H".
    iApply (wp_wand with "H"). iIntros (v)
      "[Hfields [(%Hv & Hx & Hw & Hseq & Hsq & Harray)|(%Hv & Hx & Hw & Hseq & Hsq & Harray)]]".
    - rewrite /truth_exit split_truth_fields. iFrame "Hfields Hsq".
      iExists γ, η. iFrame "Hx". iLeft. by iFrame.
    - rewrite /truth_exit split_truth_fields. iFrame "Hfields Hsq".
      iExists γ, η. iFrame "Hx". iRight. by iFrame.
  Qed.

  Theorem wp_reserved_truth op api entry client append env e :
    ordinary_pointer syms p -> feature flags (1 ≪ 25) = true -> 0 < k ≤ max_int u32 ->
    callback_entries syms nb op api entry client append -∗ view -∗
    append_entries env append -∗ grow_entries env e -∗ rollback_entries e k -∗
    list_services token o c d e -∗ truth_initial token o c d thread interp cls mt pool p t base item flags k cap -∗
    WP call_ptr client p {{ truth_exit op }}.
  Proof.
    iIntros (Hordinary Hflag Hk) "(Hclient & Hentry & Hrest)".
    iPoseProof (relay_client (E := nat) p op api entry client with "Hclient Hentry") as "Hrelay".
    by iApply (wp_reserved_truth_via op api client append env e Hordinary Hflag Hk with "Hrelay Hrest").
  Qed.
End Linked.
