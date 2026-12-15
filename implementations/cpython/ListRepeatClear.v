From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage Contract.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Sequence Memory.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ReferenceCode ReferenceWrappers Retain ListRows ListRuntime ListSetRelease ListRetain
  ListRepeatSlot ListRepeatModel
  ListRepeatReturn ListDeleteCounts ListSlots ListResizeFrame MemoryGC
  ListClearFrame ListClearLoop ListClear ListClearCounts ListClearDrops.

Local Open Scope Z_scope.

Section Clear.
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

  Definition repeat_clear_entries l c :=
    (clear_entries c (rl_clear l) ∗ free_api (aligned_ticket token) MemDomain (cl_mem_free c) ∗
      list_release_entries token γ η ptr outside resident reserve effects (cl_xdecref c))%I.

  (* The returned reference is created only after the whole drop loop.
     A reentrant finalizer may already have repopulated the empty list. *)
  Lemma wp_repeat_clear l c w x header items n pool :
    (∀ z w, on_item_release effects z w w) ->
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    n ≤ 0 ->
    repeat_clear_entries l c -∗ repeat_retain l -∗ receiver (ptr x) x -∗
    deletion_state token γ η ptr outside resident w x header items -∗
    stored_list token ptr x header items -∗ reserve pool None -∗
    WP call_ptr (rl_clear l) (ptr x)
      {{ _, repeat_success l (ptr x) (output (ptr x) x
           (combine_sequence ops InPlace x (RepeatBy n) w)) }}.
  Proof.
    iIntros (Hsame Hrow Hclass Hn) "(Hclear & Hfree & Hrelease) Hnew Hp Hstate Hentry Hpool".
    iPoseProof (wp_list_release _ _ _ _ _ _ _ _ _ Hsame with "Hrelease") as "#Hdrop".
    iDestruct "Hentry" as (base cap flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    iEval (rewrite -(length_fmap ptr items)) in "Hheader".
    iApply (wp_list_clear token c _ _ _ (ptr <$> items) _ _
      with "Hclear Hfree Hheader Hslots").
    iIntros "Hheader".
    iMod (commit_clear token γ η ptr outside resident reserve w x header items pool None
      with "Hstate [Htype Hflags Hheader] Hpool") as "[Hw Hrefs]".
    { iExists NULL_loc, 0%Z, flags. iFrame "Htype Hflags Hheader".
      iSplit; first done. iApply list_slots_empty. }
    have Hrev : ptr <$> rev items = rev (ptr <$> items) by apply map_rev.
    rewrite -Hrev -clear_binding_eq. iModIntro.
    iPoseProof (clear_drop_run _ _ _ _ _ _ _ _ _ _ _ _
      with "Hdrop Hrefs Hw") as "Hdrain".
    iEval (rewrite -clear_binding_eq) in "Hdrain".
    iApply (run_wand with "Hdrain"). iIntros (_) "Hdone".
    iDestruct "Hdone" as (after Hdrain) "Hw".
    iApply (wp_repeat_return with "Hnew Hp Hw").
    by apply (proj2 (repeat_clear effects _ _ _ w x header items n _ _ Hn Hrow Hclass)).
  Qed.
End Clear.
