From SnakeEyes.Runtime Require Import Objects Result Indexed SequenceStorage TupleView GraphTuple Tracing.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.Palladium Require Import Sequences ProjectionRuns ProjectionPair TupleRelation.
From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Reference Indexed.
From SnakeEyes.Examples.Indexed Require Import Code.
From SnakeEyes.CPython Require Import IndexedCode IndexError IndexBorrow ReferenceCode
  ReferenceCounts IndexRead Increment.
From SnakeEyes.Examples.Length Require Import PairedTuple TupleHeap TupleCall TupleCounts.

(* Sequence two actual invocations of the generated client. The first
   result remains owned across the second call, including a miss. *)
Section Twice.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option Id -> iProp Σ.
  Variable fault : Id.
  Local Notation runtime := (counted_runtime γ ptr outside (tuple_rest ptr rest)).
  Local Notation receiver := (counted_receiver γ ptr).
  Local Notation owned := (counted_owned γ ptr).
  Variable x : Id.
  Variable header : sequence_header Id.
  Variable items : list Id.
  Variable w : sequence_state Id.
  Variable roots : gmultiset Id.
  Local Notation h := (objects w).
  Local Notation pair i j := (projection_pair roots (max_int ssize_t) fault x items i j w).
  Local Notation answer j := (item_result fault items j).

  Definition on_tuple_miss env j : iProp Σ :=
    (⌜at_index items j = None⌝ -∗
      index_globals runtime TuplePayload env ∗
      index_setter (tuple_arrays fault) runtime TuplePayload env)%I.

  Theorem wp_tuple_project_twice env client get retain helper xinc inc p iv jv i j y :
    val_to_Z iv ssize_t = Some i -> val_to_Z jv ssize_t = Some j ->
    at_index items i = Some y -> consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published TuplePayload items) ->
    live h fault -> rooted h roots ->
    tuple_ref_entries env client get retain helper xinc inc -∗ array_checks env -∗
    on_tuple_miss env j -∗ receiver p x -∗ runtime h None -∗
    WP call_index client p iv {{ first, WP call_index client p jv {{ second,
      receiver p x ∗ ⌜pair i j y (answer j)⌝ ∗
      ⌜val_to_loc first = Some (ptr y) ∧ (ptr y).2 ≠ 0⌝ ∗ root γ y ∗
      new_ref_result runtime owned (answer j) h second }} }}.
  Proof.
    iIntros (Hi Hj Hy Hvalid Hrow Hfault Hroots) "#Hentries #Hchecks Hmiss Hp Hw".
    iAssert ⌜heap_closed h⌝%I as %Hclosed.
    { iDestruct "Hw" as (rs) "[Hs _]". by iApply (store_closed with "Hs"). }
    have Hpair := paired_projections roots (max_int ssize_t) fault x items i j w header
      TuplePayload Hclosed Hvalid Hrow Hroots Hfault y Hy.
    iPoseProof (wp_tuple_projection_hit γ ptr outside rest fault x header items w roots
      env client get retain helper xinc inc p iv i y Hi Hy Hvalid Hrow Hfault Hroots
      with "Hentries Hchecks Hp Hw") as "H".
    iApply (wp_wand with "H"). iIntros (first) "(Hp & _ & %Hfirst & Hfirst & Hw)".
    rewrite /item_result. destruct (at_index items j) as [z|] eqn:Hz.
    - iPoseProof (wp_tuple_projection_hit γ ptr outside rest fault x header items w roots
        env client get retain helper xinc inc p jv j z Hj Hz Hvalid Hrow Hfault Hroots
        with "Hentries Hchecks Hp Hw") as "H".
      iApply (wp_wand with "H"). iIntros (second) "($ & _ & %Hsecond & Hsecond & Hw)".
      rewrite /item_result Hz in Hpair. iFrame "Hfirst". iSplit; first done. iSplit; first done.
      rewrite /new_ref_result /=. iFrame "Hw". iExists (ptr z). by iFrame.
    - iDestruct ("Hmiss" with "[]") as "[Hglobals Hsetter]"; first done.
      iPoseProof (wp_tuple_projection_miss γ ptr outside rest fault x header items w roots
        env client get retain helper xinc inc p jv j Hj Hz Hvalid Hrow Hfault Hroots
        with "Hentries Hchecks Hglobals Hsetter Hp Hw") as "H".
      iApply (wp_wand with "H"). iIntros (second) "($ & _ & %Hnull & Hw)".
      rewrite /item_result Hz in Hpair. rewrite /new_ref_result /=. by iFrame.
  Qed.

  (* The two roots remain separate even though the returned values
     both decode to the same address. Neither call needs an error path. *)
  Theorem wp_tuple_aliases env client get retain helper xinc inc p iv jv i j y :
    val_to_Z iv ssize_t = Some i -> val_to_Z jv ssize_t = Some j ->
    at_index items i = Some y -> at_index items j = Some y -> consistent (storage w) ->
    payloads (storage w) !! x = Some (header,Published TuplePayload items) ->
    live h fault -> rooted h roots ->
    tuple_ref_entries env client get retain helper xinc inc -∗ array_checks env -∗
    receiver p x -∗ runtime h None -∗
    WP call_index client p iv {{ first, WP call_index client p jv {{ second,
      receiver p x ∗ ⌜pair i j y (Returned y)⌝ ∗
      ⌜val_to_loc first = Some (ptr y) ∧ val_to_loc second = Some (ptr y) ∧ (ptr y).2 ≠ 0⌝ ∗
      root γ y ∗ root γ y ∗
      ∃ n, ⌜alias_count outside h y ≤ n⌝ ∗ low_count (ptr y) n ∗
        (low_count (ptr y) n -∗ runtime h None) }} }}.
  Proof.
    iIntros (Hi Hj Hfirst Hsecond Hvalid Hrow Hfault Hroots) "Hentries Hchecks Hp Hw".
    iPoseProof (wp_tuple_project_twice env client get retain helper xinc inc p iv jv i j y
      Hi Hj Hfirst Hvalid Hrow Hfault Hroots with "Hentries Hchecks [] Hp Hw") as "H".
    { iIntros (Hnone). congruence. }
    iApply (wp_wand with "H"). iIntros (first) "H".
    iApply (wp_wand with "H"). iIntros (second) "H".
    iEval (rewrite /item_result Hsecond) in "H".
    iDestruct "H" as "($ & $ & %Hone & Hfirst & Hout & Hw)".
    iDestruct "Hout" as (q Htwo) "[-> Hsecond]".
    iSplit; first by iPureIntro; intuition.
    by iApply (inspect_alias_count with "Hfirst Hsecond Hw").
  Qed.
End Twice.
