From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment Immortal CountWord ReferenceCounts
  ReferenceWrappers ReleaseCode Release ReleaseCounts.

Local Open Scope Z_scope.

Section Word.
  Context `{!refinedcG Σ}.

  Lemma low_full_agree p n m q :
    m ∈ u32 -> low_count p n -∗ full_count p m q -∗ ⌜n = m⌝.
  Proof.
    iIntros (Hm) "(_ & _ & Hn) (_ & _ & Hm)".
    iDestruct "Hn" as (v r [Hv _]) "Hn". iDestruct "Hm" as (u Hu) "Hm".
    destruct (split_words _ _ Hm Hu) as (lo & hi & -> & Hlo & _).
    have Hlow : low_word p = p by rewrite /low_word offset_loc_0 /GetMemberLoc /= shift_loc_0.
    have Hfull : full_word p = p by rewrite /full_word /GetMemberLoc /= shift_loc_0.
    rewrite Hlow Hfull heap_mapsto_app. iDestruct "Hm" as "[Hlo _]".
    iDestruct (heap_mapsto_agree with "Hn Hlo") as %Heq.
    { by rewrite (val_to_Z_length _ _ _ Hv) (val_to_Z_length _ _ _ Hlo). }
    iPureIntro. congruence.
  Qed.

  Definition decref_entries api :=
    (∃ xdec dec dealloc check,
      fntbl_entry api (impl_Py_DecRef xdec) ∗ fntbl_entry xdec (impl_Py_XDECREF dec) ∗
      fntbl_entry dec (impl_Py_DECREF dealloc check) ∗
      fntbl_entry check impl_snakeeyes_immortal_bit)%I.

  Lemma wp_decref_known api p (Q : iProp Σ) :
    decref_entries api -∗ (∀ dealloc, can_release dealloc p Q) -∗
    WP call_ptr api p {{ _, Q }}.
  Proof.
    iIntros "Hfn Hrelease".
    iDestruct "Hfn" as (xdec dec dealloc check) "(Hapi & Hxdec & Hdec & Htest)".
    iSpecialize ("Hrelease" $! dealloc).
    iAssert (loc_in_bounds p 0) as "#Hb".
    { iDestruct "Hrelease" as (n q _) "[[#Hb _] _]".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hmin _].
    rewrite /min_alloc_start in Hmin.
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc p) with "Hapi").
    iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc p) with "Hxdec []").
    { by iApply wp_if_precond_alloc. }
    rewrite decide_False; last by intros ->; simpl in Hmin; lia.
    by iApply (release_nonnull with "Hdec Htest Hrelease").
  Qed.
End Word.

Section Release.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id} {E : Type}.
  Variable γ : object_names.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable rest : object_heap Id -> option E -> iProp Σ.
  Local Notation runtime := (release_runtime γ ptr outside rest).

  (* The extra low-word share prevents reaching a zero word. The
     runtime supplies the rest of the eight-byte header read, and the
     client consumes exactly one root even on the no-store path. *)
  Theorem wp_saturated_release api w x err :
    decref_entries api -∗ low_count (ptr x) (max_int u32) -∗
    root γ x -∗ runtime w err -∗
    WP call_ptr api (ptr x) {{ _, low_count (ptr x) (max_int u32) ∗ runtime w err }}.
  Proof.
    iIntros "Hapi Hsat Hroot Hw".
    iDestruct "Hw" as (roots) "(Hstore & Hcounts & Hupper & Hrest)".
    iApply (wp_decref_known with "Hapi"). iIntros (dealloc).
    iApply (counted_release_cont with "Hroot Hstore Hcounts Hupper").
    iSplit.
    - iIntros (d _ _ _) "_ _ Hzero".
      iDestruct (low_full_agree with "Hsat Hzero") as %Hbad; done.
    - iIntros "Hstore Hcounts Hupper". iFrame "Hsat". iExists _. by iFrame.
  Qed.
End Release.
