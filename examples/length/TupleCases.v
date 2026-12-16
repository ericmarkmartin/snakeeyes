From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage TupleView GraphTuple Tracing.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Sequences ProjectionRuns ProjectionPair TupleRelation
  Examples TupleExamples TupleEscape PairEscape.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Reference Indexed.
From SnakeEyes.Examples.Indexed Require Import Code.
From SnakeEyes.CPython Require Import IndexedCode IndexError IndexBorrow ReferenceCode
  ReferenceCounts IndexRead Increment.
From SnakeEyes.Examples.Length Require Import PairedTuple TupleHeap TupleCall TupleCounts TupleTwice.

Section Cases.
  Context `{!refinedcG Σ, !objectsG Σ nat}.
  Variable γ : object_names.
  Variable ptr : nat -> loc.
  Variable outside : object_heap nat -> nat -> nat.
  Variable rest : object_heap nat -> option nat -> iProp Σ.
  Local Notation receiver p := (counted_receiver γ ptr p 3%nat).
  Local Notation runtime := (counted_runtime γ ptr outside (tuple_rest ptr rest)).
  Local Notation model := (tuple_arrays 5%nat).
  Local Notation pair := (projected_twice (max_int ssize_t)).

  Lemma repeated_count : 4 ≤ alias_count outside tuple_heap 4%nat.
  Proof.
    have Hedges : multiplicity 4%nat (graph_incoming tuple_heap) = 2%nat by vm_compute.
    rewrite /alias_count /external_count /immortal_threshold Hedges. lia.
  Qed.

  (* The two slots of tuple 3 both contain identity 4. They account
     for two incoming edges. The generated client acquires two more
     roots, so the CPython count word is at least four. *)
  Theorem wp_two_aliases env client get retain helper xinc inc p iv jv :
    val_to_Z iv ssize_t = Some 0 -> val_to_Z jv ssize_t = Some 1 ->
    tuple_ref_entries env client get retain helper xinc inc -∗ array_checks env -∗
    receiver p -∗ runtime tuple_heap None -∗
    WP call_index client p iv {{ first, WP call_index client p jv {{ second,
      receiver p ∗ ⌜pair 0 1 4%nat (Returned 4%nat)⌝ ∗
      ⌜val_to_loc first = Some (ptr 4%nat) ∧ val_to_loc second = Some (ptr 4%nat) ∧
        (ptr 4%nat).2 ≠ 0⌝ ∗ root γ 4%nat ∗ root γ 4%nat ∗
      ∃ n, ⌜4 ≤ n⌝ ∗ low_count (ptr 4%nat) n ∗
        (low_count (ptr 4%nat) n -∗ runtime tuple_heap None) }} }}.
  Proof.
    iIntros (Hi Hj) "Hentries Hchecks Hp Hw".
    destruct tuple_valid as (_ & Hvalid & Hlive).
    iPoseProof (wp_tuple_aliases γ ptr outside rest 5%nat 3%nat receiver_header tuple_items
      tuple_state ∅ env client get retain helper xinc inc p iv jv 0 1 4%nat
      Hi Hj eq_refl eq_refl Hvalid eq_refl Hlive escape_empty with
      "Hentries Hchecks Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (first) "H".
    iApply (wp_wand with "H"). iIntros (second) "($ & $ & $ & $ & $ & Hcount)".
    iDestruct "Hcount" as (n Hbound) "[Hcell Hclose]". iExists n. iFrame.
    iPureIntro. exact (Z.le_trans _ _ _ repeated_count Hbound).
  Qed.

  (* The out-of-range second client returns NULL. Its pending
     exception does not consume the first successful reference. *)
  Theorem wp_retained_on_miss env client get retain helper xinc inc p iv jv :
    val_to_Z iv ssize_t = Some 0 -> val_to_Z jv ssize_t = Some 4 ->
    tuple_ref_entries env client get retain helper xinc inc -∗ array_checks env -∗
    index_globals runtime TuplePayload env -∗ index_setter model runtime TuplePayload env -∗
    receiver p -∗ runtime tuple_heap None -∗
    WP call_index client p iv {{ first, WP call_index client p jv {{ second,
      receiver p ∗ ⌜pair 0 4 4%nat (Raised 5%nat)⌝ ∗
      ⌜val_to_loc first = Some (ptr 4%nat) ∧ (ptr 4%nat).2 ≠ 0⌝ ∗ root γ 4%nat ∗
      ⌜val_to_loc second = Some NULL_loc⌝ ∗ runtime tuple_heap (Some 5%nat) }} }}.
  Proof.
    iIntros (Hi Hj) "Hentries Hchecks Hglobals Hsetter Hp Hw".
    destruct tuple_valid as (_ & Hvalid & Hlive).
    iApply (wp_tuple_project_twice γ ptr outside rest 5%nat 3%nat receiver_header tuple_items
      tuple_state ∅ env client get retain helper xinc inc p iv jv 0 4 4%nat
      Hi Hj eq_refl Hvalid eq_refl Hlive escape_empty with
      "Hentries Hchecks [Hglobals Hsetter] Hp Hw").
    iIntros "_". by iFrame.
  Qed.
End Cases.
