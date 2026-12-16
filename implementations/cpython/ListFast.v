From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Reference Sequence.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ReferenceCode ReferenceWrappers Retain ListRetain ListRows ListRuntime ListSetRelease
  Fields SizeDispatch SequenceCheck TruthDispatch SequenceFast.

Local Open Scope Z_scope.

Section Fast.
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

  Lemma valid_flags t flags : ⊢ valid_pointer (type_flags t flags) t.
  Proof.
    iIntros "!> (#Hb & _ & Hcell)". iDestruct "Hcell" as (q v Hv) "Hcell".
    iSplit; first by iApply (loc_in_bounds_shorten with "Hb"); lia.
    iApply (alloc_alive_loc_mono (t at{ProtocolCode.struct__typeobject}ₗ "tp_flags")); first done.
    iApply (heap_mapsto_alive with "Hcell"). by rewrite (val_to_Z_length _ _ _ Hv).
  Qed.

  Definition fast_retain f : iProp Σ :=
    (∃ inc, fntbl_entry (sf_newref f) (impl__Py_NewRef inc) ∗
      fntbl_entry inc impl_Py_INCREF)%I.

  (* The message may point to the external C literal used by
     list_extend_lock_held. This branch never reads the literal. *)
  Theorem wp_fast_list f api p message x w header items :
    payloads w !! x = Some (header, Published ListPayload items) ->
    ptr (sequence_class header) = sf_list f ->
    fast_entries f api -∗ fast_retain f -∗ receiver p x -∗ runtime w None -∗
    WP call_pair api p message {{ v, ⌜v = val_of_loc p⌝ ∗
      receiver p x ∗ owned p x ∗ runtime w None }}.
  Proof.
    iIntros (Hrow Htype) "Hapi Hnew Hp Hw".
    iDestruct "Hnew" as (inc) "[Hnew Hinc]".
    iDestruct "Hw" as (roots pool Hresident) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hp") as %[-> Hlive].
    have Hitems : storage_contents ListPayload w x = Some items.
    { by rewrite /storage_contents Hrow /= initialized_full. }
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (h Hrow')
      "(Hpub & Hentry & Hrest)".
    rewrite Hrow in Hrow'. injection Hrow' as <-.
    iDestruct "Hentry" as (base cap flags Hflag)
      "(Hclass & Hflags & Hheader & Hslots)".
    iEval (rewrite Htype) in "Hflags Hclass".
    iPoseProof (valid_flags (sf_list f) flags) as "#Hvalid".
    iApply (wp_PySequence_Fast_exact f api (ptr x) message (sf_list f) _ _ ltac:(by left)
      with "Hapi Hvalid Hvalid Hclass Hflags").
    iIntros "Hclass Hflags".
    iPoseProof (close_list_row _ _ _ _ _ _ _ _ Hrow with
      "Hpub [Hclass Hflags Hheader Hslots] Hrest") as "Hrows".
    { iExists base, cap, flags. rewrite Htype. by iFrame. }
    iPoseProof (list_retain_live token γ η ptr outside resident reserve x w None Hlive
      with "[Hseq Hcounts Hupper Hrows Hpool]") as "Hretain".
    { iExists roots, pool. by iFrame. }
    iApply (wp_reference_inline _ _ _ _ _ (val_to_of_loc (ptr x)) with "Hnew").
    iApply (wp_retain with "Hinc"). iApply (can_retain_mono with "Hretain").
    iIntros "[Hroot Hw]". by iFrame.
  Qed.
End Fast.
