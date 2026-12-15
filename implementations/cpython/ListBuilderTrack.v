From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Reference Construction Unary.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListRows ListRuntime ListBuilderRows ListNewServices ListVacant
  Increment CountWord Immortal Decrement ReleaseCode SizeDispatch SequenceCheck GCTrackFrame GCTrack
  ListNewFrame ListNewSpace ListBuilderRegister ListBuilderSource.

Local Open Scope Z_scope.

Section Rollback.
  Context `{!refinedcG Σ}.
  Context {W E : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable ready : W -> loc -> iProp Σ.

  (* List storage allocation has failed before GC tracking. The
     deallocator runs with the whole count word zeroed, a null item
     pointer and no initialized size or capacity guarantee. *)
  Definition list_discard e :=
    (∃ dispose check,
      fntbl_entry (ln_dec e) (impl_Py_DECREF dispose check) ∗
      (fntbl_entry check impl__Py_IsImmortal ∨ fntbl_entry check impl_snakeeyes_immortal_bit) ∗
      □ ∀ w p, ready w p -∗ gc_fresh p -∗ object_type p (ln_type e) -∗
        blank_size p -∗ blank_capacity p -∗ list_null_items p -∗ full_count p 0 1 -∗
        WP call_ptr dispose p {{ _, runtime w None }})%I.

  Lemma list_cancel_discard e :
    list_discard e -∗ list_cancel runtime (untracked_list ready e) e.
  Proof.
    iIntros "Hdiscard". iDestruct "Hdiscard" as (dispose check) "(#Hdec & Hcheck & #Hfree)".
    iDestruct "Hcheck" as "[#Hsigned|#Hbits]";
      iIntros "!>" (w p) "(Htype & Hlo & Hhi & Hfresh & Hready) Hsize Hcap Hitems";
      iDestruct (join_count with "Hlo Hhi") as (q [Hbad| ->]) "[Hfull _]";
      try by discriminate.
    - iApply (wp_decrement_mortal _ _ _ _ 1 _ ltac:(done) with "Hdec Hsigned Hfull").
      by iApply ("Hfree" with "Hready Hfresh Htype Hsize Hcap Hitems").
    - iApply (wp_decrement_bit _ _ _ _ 1 1%Qp _ ltac:(done) ltac:(done) with "Hdec Hbits Hfull").
      by iApply ("Hfree" with "Hready Hfresh Htype Hsize Hcap Hitems").
  Qed.
End Rollback.

Section Track.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable effects : sequence_effects Id loc.
  Local Notation rows := (builder_rows token γ η ptr).
  Local Notation runtime := (list_runtime_rows γ η ptr outside resident reserve rows).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation model := (storage_construction effects).
  Local Notation shell := (builder_shell γ η ptr).
  Local Notation building := (list_building token ptr shell).
  Variable ready : sequence_world Id -> loc -> iProp Σ.
  Local Notation cls := (family_class effects ListPayload).
  Local Notation registered := (list_registered token γ η ptr outside resident reserve effects).

  (* A successful generation append consumes the detached GC prefix.
     The remaining heap resources are returned to the runtime. *)
  Definition list_tracking e :=
    (∃ c, ⌜ln_type e = ptr cls⌝ ∗ track_entries c (ln_track e) ∗
      □ ∀ w p, ready w p -∗ ∃ x flags t interp head objects,
        ⌜p = ptr x ∧ sequence_heap w !! x = None ∧ outside x = 0%nat ∧
          is_class (sequence_heap w) cls ∧ feature flags (1 ≪ 25) = true⌝ ∗
        type_flags (ptr cls) flags ∗ low_count (ptr cls) (max_int u32) ∗
        track_context c t interp head ∗ gc_generation head objects ∗
        (track_context c t interp head -∗ gc_generation head (objects ++ [p]) -∗
          runtime w None))%I.

  Lemma list_track_storage e :
    list_tracking e -∗ list_track (untracked_list ready e) registered e.
  Proof.
    iIntros "Htrack". iDestruct "Htrack" as (c Hcls) "[#Hentries #Hopen]".
    iIntros "!>" (w p) "(Htype & Hlo & Hhi & Hfresh & Hready)".
    iDestruct ("Hopen" with "Hready") as (x flags t interp head objects Hx)
      "(Hflags & Hsat & Hctx & Hg & Hclose)".
    iPoseProof (wp_track_append with "Hentries Hctx Hg Hfresh") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[Hctx Hg]".
    iExists x, flags. rewrite Hcls. iFrame. iSplit; first done.
    by iApply ("Hclose" with "Hctx Hg").
  Qed.
End Track.
