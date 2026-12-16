From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed.
From SnakeEyes.CPython Require Import SequenceCheck ReferenceCounts ReservePool ListRuntime
  TupleCommit TupleAliases TupleInspect.

Local Open Scope Z_scope.

Section Inspect.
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
  Local Notation row := (tuple_row γ η ptr effects).
  Local Notation cls := (family_class effects TuplePayload).
  Implicit Types (w : sequence_world Id) (x y : Id) (ys : list Id).

  Lemma tuple_protects_item x ys y w err :
    y ∈ ys -> row x ys -∗ runtime w err -∗
    ⌜(0 < multiplicity y (graph_incoming (sequence_heap w)))%nat⌝.
  Proof.
    iIntros (Hy) "[Hpub _] Hw". iDestruct "Hw" as (roots pool _) "[Hseq _]".
    iDestruct (payload_lookup with "Hseq Hpub") as %Hrow.
    iDestruct "Hseq" as "(%Hconsistent & _)". iPureIntro.
    have Hin : y ∈ graph_incoming (sequence_heap w).
    { apply graph_incoming_spec. eexists x, _. split; first exact (Hconsistent _ _ _ Hrow).
      rewrite tuple_record /strong_edge. by right; right; right. }
    multiset_solver.
  Qed.

  Definition tuple_observe e drop x ys flags iv y w :=
    (WP call_ptr (inspect_size_client e) (ptr x) {{ size,
      ⌜val_to_Z size ssize_t = Some (Z.of_nat (length ys))⌝ ∗
      WP call_index (inspect_ref_client e) (ptr x) iv {{ v,
        ⌜v = val_of_loc (ptr y)⌝ ∗
        WP Call (Val drop) [Val v] {{ _,
          type_flags (ptr cls) flags ∗ row x ys ∗ root γ x ∗ runtime w None }} }} }})%I.

  (* The stored edge keeps the returned element live across the
     discharge of the extra reference acquired by client_tuple_ref. *)
  Theorem wp_tuple_observe e drop x ys flags iv i y w :
    val_to_Z iv ssize_t = Some i -> at_index ys i = Some y ->
    feature flags (1 ≪ 26) = true -> ¬ resident x ->
    inspection_code e -∗ tuple_drop drop -∗ type_flags (ptr cls) flags -∗
    row x ys -∗ root γ x -∗ runtime w None -∗ tuple_observe e drop x ys flags iv y w.
  Proof.
    iIntros (Hi Hhit Hflags Hnr) "Hcode Hdrop Hflags Hrow Hroot Hw".
    iDestruct (tuple_protects_item x ys y w None (index_member _ _ _ Hhit)
      with "Hrow Hw") as %Hedge.
    iPoseProof (wp_fresh_tuple_inspect token γ η ptr outside resident reserve effects
      e ys flags iv x w i y Hi Hhit Hflags Hnr with "Hcode Hflags Hrow Hroot Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (size) "[$ Hrun]".
    iApply (wp_wand with "Hrun"). iIntros (v) "(%Hv & Hflags & Hrow & Hroot & Hitem & Hw)".
    destruct Hv as [Hv Hnz].
    destruct (val_of_to_loc _ _ Hv) as [->|[_ Hnull]]; last by rewrite Hnull in Hnz.
    iSplit; first done.
    iPoseProof (wp_tuple_alias_drop token γ η ptr outside resident reserve drop y w None
      Hedge with "Hdrop Hitem Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (u) "Hw". by iFrame.
  Qed.
End Inspect.
