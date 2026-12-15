From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Sequence.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ReferenceCode ReferenceWrappers Retain ListRows ListRuntime ListSetRelease ListRetain
  ListRepeatSlot ListRepeatModel ListRepeatReturn ListDeleteCounts ListRepeatClear
  ListClearFrame ListResizeFrame ListCells RepeatProbe ListRepeatFrame ListRepeatGuard
  ListRepeatReserve ListRepeatRoute ListRepeatCode ListRoots
  ListRepeatApi BulkCounts ListRegion ListRepeatGrow.

Local Open Scope Z_scope.

Section Runtime.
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
  Variable empty : Id.
  Variable other : sequence_ops (sequence_world Id) Id loc.
  Local Notation owned := (counted_owned γ ptr).
  Local Notation ops := (product_ops effects (max_int i64) empty other).
  Local Notation output := (sequence_result runtime receiver owned).

  Local Notation runtime_at := (list_runtime_at token γ η ptr outside resident reserve).
  Local Notation service := (repeat_support token γ η ptr outside resident reserve effects).

  (* The bound is needed only if a successful allocation could reach
     the extra reference stores. In particular, a representable length
     can still have an unrepresentable byte count. *)
  Definition repeat_budget w roots items n :=
    1 < n -> 8 * (Z.of_nat (length items) * n) ≤ max_int i64 ->
    budgeted_items outside (sequence_heap w) roots items (Z.to_nat (n-1)).

  Definition repeat_input w items n :=
    (∃ roots, ⌜repeat_budget w roots items n⌝ ∗ runtime_at roots w None)%I.

  Definition repeat_services env r l c check copy items n :=
    service l c items n (⌜signed_blocks token⌝ ∗
      repeat_growth_code token reserve effects env r l check copy)%I.

  Lemma repeat_unbounded_input w items n :
    (∀ roots, repeat_budget w roots items n) ->
    runtime w None -∗ repeat_input w items n.
  Proof.
    iIntros (Hok) "Hw". iDestruct "Hw" as (roots) "Hw". iExists roots.
    iSplit; first by iPureIntro; apply Hok. done.
  Qed.

  Lemma repeat_saturated_input w items n :
    (∀ y, y ∈ items -> max_int u32 ≤ Z.of_nat (outside y)) ->
    runtime w None -∗ repeat_input w items n.
  Proof.
    intros Hfixed. apply repeat_unbounded_input. intros roots _ _ y Hy.
    right. specialize (Hfixed _ Hy). rewrite /external_count. lia.
  Qed.

  Lemma repeat_services_at roots env r l c check copy w x header items n :
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    repeat_budget w roots items n ->
    repeat_services env r l c check copy items n -∗
    service l c items n (repeat_extension_at token γ η ptr outside resident reserve
      effects empty other roots l w x header items n).
  Proof.
    iIntros (Hrow Hclass Hbudget) "Hservices".
    rewrite /repeat_services /repeat_support. repeat case_decide; try done.
    iDestruct "Hservices" as "[%Hsigned Hgrowth]".
    by iApply (repeat_positive token γ η ptr outside resident reserve effects empty other
      env r l check copy w roots x header items n Hrow Hclass Hsigned
      ltac:(lia) ltac:(lia) ltac:(lia) (Hbudget ltac:(lia)) with "Hgrowth").
  Qed.

  (* All branches of the exact-list in-place slot. The representation
     checks are local to the input. The result is the ordinary C API
     postcondition and the two fields used for direct dispatch. *)
  Theorem wp_PySequence_InPlaceRepeat_list env r l c check copy e api size table fn
      p iv n w x header items :
    val_to_Z iv i64 = Some n ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    fntbl_entry api (inplace_repeat_body e) -∗ fntbl_entry (rp_type e) impl_Py_TYPE -∗
    list_repeat_path ptr effects table fn -∗ fntbl_entry (fn_loc fn) (list_repeat_slot l) -∗
    repeat_checks l size -∗ repeat_retain l -∗ repeat_services env r l c check copy items n -∗
    receiver p x -∗ repeat_input w items n -∗
    WP call_index api p iv {{ v, list_repeat_path ptr effects table fn ∗
      output p x (combine_sequence ops InPlace x (RepeatBy n) w) v }}.
  Proof.
    iIntros (Hi Hrow Hclass) "Hapi Hget Hpath Hslot Hchecks Hnew Hservices Hp Hinput".
    iDestruct "Hinput" as (roots Hbudget) "Hw".
    iApply (wp_repeat_dispatch_at token γ η ptr outside resident reserve effects empty other
      roots e api l c size table fn p iv n w x header items Hi Hrow Hclass
      with "Hapi Hget Hpath Hslot Hchecks Hnew [Hservices] Hp Hw").
    by iApply (repeat_services_at _ _ _ _ _ _ _ _ _ _ _ _ Hrow Hclass Hbudget with "Hservices").
  Qed.
End Runtime.
