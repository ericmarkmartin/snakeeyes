From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage SequenceClear.
From SnakeEyes.CAPI Require Import Unary Reference Memory.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime ListSetRelease ListDeleteCounts
  MemoryGC ListSlots ListResizeFrame ListClearFrame ListClearLoop
  ListClearPublic ListClearCounts ListClearDrops.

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

  Definition clear_runtime_entries s c api : iProp Σ :=
    (clear_public_entries s c api ∗ free_api (aligned_ticket token) MemDomain (cl_mem_free c) ∗
     list_release_entries token γ η ptr outside resident reserve effects (cl_xdecref c))%I.

  (* Clearing publishes the empty row before any finalizer runs.
     Every release may reenter the interpreter. The postcondition returns
     the resulting world, retaining the original exception indicator. *)
  Theorem wp_clear_runtime s c api :
    (∀ z w, on_item_release effects z w w) ->
    clear_runtime_entries s c api -∗
    □ ∀ p x header items w err,
      ⌜payloads w !! x = Some (header, Published ListPayload items)⌝ -∗
      receiver p x -∗ runtime w err -∗
      WP call_ptr api p {{ v, ⌜val_to_Z v i32 = Some 0%Z⌝ ∗ receiver p x ∗
        ∃ after, ⌜drain_items effects (rev items)
          (put_payload w x header (Published ListPayload [])) after⌝ ∗ runtime after err }}.
  Proof.
    iIntros (Hsame) "(#Hclear & #Hfree & Hrelease)".
    iPoseProof (wp_list_release _ _ _ _ _ _ _ _ _ Hsame with "Hrelease") as "#Hdrop".
    iIntros "!>" (p x header items w err Hrow) "Hp Hw".
    iDestruct "Hw" as (roots pool Hlive) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hlive with "Hseq Hp") as %[-> _].
    have Hitems := public_contents effects _ _ _ _ _ Hrow.
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (h Hrow')
      "(Hpub & Hentry & Hrest)".
    rewrite Hrow in Hrow'. injection Hrow' as <-.
    iDestruct "Hentry" as (base cap flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    iEval (rewrite -(length_fmap ptr items)) in "Hheader".
    set mid := put_payload w x header (Published ListPayload []).
    set R := (∃ after, ⌜drain_items effects (rev items) mid after⌝ ∗ runtime after err)%I.
    iPoseProof (wp_PyList_Clear token s c api _ _ _ base (ptr <$> items) cap R Hflag
      with "Hclear Hfree Htype Hflags Hheader Hslots [-Hp]") as "Hrun".
    { iIntros "Htype Hflags Hheader".
      iMod (commit_clear token γ η ptr outside resident reserve w x header items pool err
        with "[Hseq Hcounts Hupper Hpub Hrest] [Htype Hflags Hheader] Hpool") as "[Hw Hrefs]".
      { iExists roots. by iFrame. }
      { iExists NULL_loc, 0%Z, flags. iFrame "Htype Hflags Hheader".
        iSplit; first done. iApply list_slots_empty. }
      have Hrev : ptr <$> rev items = rev (ptr <$> items) by apply map_rev.
      rewrite -Hrev. iModIntro. by iApply (clear_drop_run with "Hdrop Hrefs Hw"). }
    iApply (wp_wand with "Hrun"). iIntros (v) "[$ Hafter]". by iFrame.
  Qed.
End Clear.
