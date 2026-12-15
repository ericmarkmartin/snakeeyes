From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Mutation SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Ternary Status Array.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts NoMemoryGuard
  GCTrackFrame ReserveState ReservePool ReserveHeap ListResizeCheck ListResizeFrame ListServices
  ListCounts ListRows ListRuntime ListAppendApi ListInsertGap ListInsert ListInsertCounts.

Local Open Scope Z_scope.

Section ListAPI.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Variable effects : sequence_effects Id loc.
  Local Notation reserve := (reserve_heap o c d t interp cls mt).
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation arrays := (storage_arrays effects).


  Theorem wp_PyList_Insert env e ins api :
    resize_allowed interp effects -> insert_entries env e ins api -∗
    list_services token o c d e -∗ list_insert_spec arrays runtime receiver api.
  Proof.
    intros Hallowed. iIntros "#Hentries #Hservices !>" (p iv q items x y w j Hiv Hitems) "Hp Hq Hw".
    iDestruct "Hw" as (roots rw Hresident) "(Hseq & Hcounts & Hupper & Hrows & Hpool)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hp") as %[-> _].
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hq") as %[-> Hy].
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (header Hrow)
      "(Hpub & Hentry & Hrest)".
    iAssert (⌜object_at (sequence_heap w) x (list_record header items)⌝)%I as %Hx.
    { iDestruct "Hseq" as "(%Hconsistent & _)". iPureIntro. by apply Hconsistent. }
    iDestruct "Hentry" as (base cap flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    iDestruct (list_slots_succ_bound with "Hslots") as %Hlen. rewrite length_fmap in Hlen.
    iPoseProof (insert_reference_live _ _ _ _ _ Hy with "Hcounts") as "Href".
    iDestruct (list_services_ready with "Hservices Hpool") as "[Hmem Hcase]".
    have Hsize : Z.of_nat (length items) = Z.of_nat (length (ptr <$> items)) by rewrite length_fmap.
    iPoseProof (wp_PyList_Insert_allocated token env e ins api (ptr x) (ptr (sequence_class header))
      flags (ptr y) base (ptr <$> items) (length items) cap iv j _ _ _ _ Hiv Hflag Hsize Hlen
      with "Hentries Hmem Htype Hflags Href Hheader Hslots Hcase") as "Hcall".
    iApply wp_fupd. iApply (wp_wand with "Hcall"). iIntros (v) "(Htype & Hflags & Hresult)".
    rewrite /list_write_post. iFrame "Hp Hq".
    iDestruct "Hresult" as "[(-> & Hheader & Hslots & Hcounts & Hpool)|[-> Hfresh]]".
    - iAssert (stored_list token ptr x header items) with "[Htype Hflags Hheader Hslots]" as "Hentry".
      { iExists base, cap, flags. by iFrame. }
      iPoseProof (close_list_row _ _ _ _ _ _ _ _ Hrow with "Hpub Hentry Hrest") as "Hrows".
      iModIntro. iExists (Raised (selected_error interp rw)), w.
      iSplit; first by iPureIntro; apply InsertFailed, Hallowed.
      iSplit; first done. iExists roots, (consume_reserve rw). by iFrame.
    - iDestruct "Hfresh" as (fresh) "(Hheader & Hslots & Hcounts & Hpool)".
      iDestruct (transfer_insert _ _ _ _ _ _ _ _ j Hx with "Hcounts Hupper") as "[Hcounts Hupper]".
      iMod (insert_edge _ _ effects _ _ _ _ _ _ j Hy with "Hseq Hpub") as "(Hseq & Hpub & %Hinsert)".
      iAssert (stored_list token ptr x header (insert_at items j y))
        with "[Htype Hflags Hheader Hslots]" as "Hentry".
      { iExists fresh, (inserted_capacity (length items) cap), flags.
        rewrite fmap_insert_at length_insert_at Nat2Z.inj_succ. by iFrame. }
      iPoseProof (update_list_row with "Hpub Hentry Hrest") as "Hrows".
      iModIntro. iExists (Returned tt), (put_payload w x header (Published ListPayload (insert_at items j y))).
      iSplit; first done. iSplit; first done. iExists roots, rw.
      iSplit; first by iPureIntro; apply residents_put. by iFrame.
  Qed.
End ListAPI.
