From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Sequence.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ReferenceCode ReferenceWrappers Retain ListRows ListRuntime ListSetRelease ListRetain
  ListRepeatSlot ListRepeatModel.

Local Open Scope Z_scope.

Section Return.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation owned := (counted_owned γ ptr).

  Definition repeat_retain l : iProp Σ :=
    (∃ inc, fntbl_entry (rl_newref l) (impl__Py_NewRef inc) ∗ fntbl_entry inc impl_Py_INCREF)%I.

  (* Derive the result root from the receiver in the world that emerges
     from the locked call. A release callback may have changed that world. *)
  Lemma wp_repeat_return l x after action :
    action (Returned x) after ->
    repeat_retain l -∗ receiver (ptr x) x -∗ runtime after None -∗
    repeat_success l (ptr x) (sequence_result runtime receiver owned (ptr x) x action).
  Proof.
    iIntros (Haction) "Hcode Hp Hw". iDestruct "Hcode" as (inc) "[Hnew Hinc]".
    iAssert (⌜live (sequence_heap after) x⌝)%I as %Hlive.
    { iDestruct "Hw" as (roots pool Hresident) "[Hseq _]".
      by iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hp") as %[_ ?]. }
    iPoseProof (list_retain_live _ _ _ _ _ _ _ _ _ _ Hlive with "Hw") as "Hretain".
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc (ptr x)) with "Hnew").
    iApply (wp_retain with "Hinc"). iApply (can_retain_mono with "Hretain").
    iIntros "[[_ Hroot] Hw]".
    iDestruct (list_root_optional with "Hroot Hw") as "[Href Hw]".
    iSplit; first done. iFrame "Hp". iExists (Returned x), after. by iFrame.
  Qed.
End Return.
