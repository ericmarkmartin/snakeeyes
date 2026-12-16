From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Mutation SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Binary Status Mutation.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReleaseCode
  NoMemoryGuard GCTrackFrame ReserveState ReservePool ReserveHeap ListTake ListAppend
  ListGrowth ListResizeFrame ListRollback ListGrow ListAllocated ListServices ListCounts
  ListRows ListRuntime.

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

  Definition list_append_code env e api : iProp Σ :=
    (append_entries env api ∗ grow_entries env e ∗
     fntbl_entry (resize_dec e) (impl_Py_DECREF (resize_dealloc e) (resize_immortal e)) ∗
     fntbl_entry (resize_immortal e) impl_snakeeyes_immortal_bit ∗
     list_services token o c d e)%I.

  (* The sequence world omits the exception reserve. The only condition
     on abstract exceptions is that a resize failure may leave this
     world intact and set the exception selected by the actual reserve. *)
  Definition resize_allowed :=
    ∀ w rw, on_index_error effects ResizeFailed w (selected_error interp rw) w.

  (* Keep the pool explicit for clients that need the identity of the
     exception and the state of the reserve after a failed allocation. *)
  Definition at_pool rw := list_runtime token γ η ptr outside resident
    (λ actual err, (⌜actual = rw⌝ ∗ reserve actual err)%I).

  Lemma reveal_pool w err :
    runtime w err ⊣⊢ ∃ rw, at_pool rw w err.
  Proof.
    iSplit.
    - iIntros "H". iDestruct "H" as (roots rw Hr) "(Hs & Hc & Hu & Hl & Hp)".
      iExists rw, roots, rw. by iFrame.
    - iIntros "H". iDestruct "H" as (rw roots actual Hr) "(Hs & Hc & Hu & Hl & _ & Hp)".
      iExists roots, actual. by iFrame.
  Qed.

  Lemma wp_append_pool env e api p q x y items w rw :
    contents arrays ListPayload w x = Some items ->
    list_append_code env e api -∗ receiver p x -∗ receiver q y -∗ at_pool rw w None -∗
    WP call_pair api p q {{ v, receiver p x ∗ receiver q y ∗
      ((⌜val_to_Z v i32 = Some 0⌝ ∗ ∃ after,
        ⌜append_call arrays x items w y (Returned tt) after⌝ ∗ at_pool rw after None) ∨
       (⌜val_to_Z v i32 = Some (-1)⌝ ∗ at_pool (consume_reserve rw) w
          (Some (selected_error interp rw)))) }}.
  Proof.
    iIntros (Hitems) "(#Hentries & #Hgrow & #Hdec & #Htest & #Hservices) Hp Hq Hw".
    iDestruct "Hw" as (roots actual Hresident) "(Hseq & Hcounts & Hupper & Hrows & -> & Hpool)".
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hp") as %[-> _].
    iDestruct (list_handle_live _ _ _ _ _ _ _ _ Hresident with "Hseq Hq") as %[-> Hy].
    iDestruct (open_list_row _ _ _ _ _ _ _ Hitems with "Hrows") as (header Hrow)
      "(Hpub & Hentry & Hrest)".
    iAssert (⌜object_at (sequence_heap w) x (list_record header items)⌝)%I as %Hx.
    { iDestruct "Hseq" as "(%Hconsistent & _)". iPureIntro. by apply Hconsistent. }
    iDestruct "Hentry" as (base cap flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    iDestruct (list_slots_succ_bound with "Hslots") as %Hlen. rewrite length_fmap in Hlen.
    iDestruct (open_append_count _ _ _ _ _ Hy with "Hcounts Hupper")
      as (k Hk) "(Hlo & Hhi & Hrestore)".
    iAssert (rollback_entries e k) as "Hrollback".
    { iFrame "Hdec". by iRight. }
    have Hsize : Z.of_nat (length items) = Z.of_nat (length (ptr <$> items)) by rewrite length_fmap.
    iPoseProof (wp_PyList_Append_reserved token o c d t interp cls mt env e api
      (ptr x) (ptr (sequence_class header)) flags (ptr y) k base (ptr <$> items)
      (length items) cap rw Hflag Hk Hlen Hsize
      with "Hentries Hgrow Hrollback Hservices Hpool Htype Hflags Hlo Hhi Hheader Hslots") as "Hcall".
    iApply wp_fupd. iApply (wp_wand with "Hcall"). iIntros (v) "(Htype & Hflags & Hhi & Hresult)".
    iFrame "Hp Hq".
    iDestruct "Hresult" as "[([-> _] & Hlo & Hheader & Hslots & Hpool)|[-> [Hlo Hfresh]]]".
    - iDestruct "Hrestore" as "[Hbad _]". iDestruct ("Hbad" with "Hlo Hhi") as "[Hcounts Hupper]".
      iAssert (stored_list token ptr x header items) with "[Htype Hflags Hheader Hslots]" as "Hentry".
      { iExists base, cap, flags. by iFrame. }
      iPoseProof (close_list_row _ _ _ _ _ _ _ _ Hrow with "Hpub Hentry Hrest") as "Hrows".
      iModIntro. iRight. iSplit; first done. iExists roots, (consume_reserve rw). by iFrame.
    - iDestruct "Hfresh" as (fresh) "(_ & Hheader & Hslots & Hpool)".
      iDestruct "Hrestore" as "[_ Hok]". iDestruct ("Hok" with "Hlo Hhi") as "[Hcounts Hupper]".
      iDestruct (transfer_append _ _ _ _ _ _ _ _ Hx with "Hcounts Hupper") as "[Hcounts Hupper]".
      iMod (append_edge _ _ effects _ _ _ _ _ _ Hy with "Hseq Hpub") as "(Hseq & Hpub & %Happend)".
      iAssert (stored_list token ptr x header (items ++ [y])) with "[Htype Hflags Hheader Hslots]"
        as "Hentry".
      { iExists fresh, (after_capacity (length items) cap), flags.
        rewrite fmap_app length_app Nat2Z.inj_add. by iFrame. }
      iPoseProof (update_list_row with "Hpub Hentry Hrest") as "Hrows".
      iModIntro. iLeft. iSplit; first done.
      iExists (put_payload w x header (Published ListPayload (items ++ [y]))).
      iSplit; first done. iExists roots, rw.
      iSplit; first by iPureIntro; apply residents_put.
      by iFrame.
  Qed.

  Theorem wp_PyList_Append env e api :
    resize_allowed -> list_append_code env e api -∗ append_spec runtime receiver arrays api.
  Proof.
    intros Hallowed. iIntros "#Hcode !>" (p q x y items w Hitems) "Hp Hq Hw".
    iDestruct (reveal_pool with "Hw") as (rw) "Hw".
    iPoseProof (wp_append_pool _ _ _ _ _ _ _ _ _ _ Hitems with "Hcode Hp Hq Hw") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & [[%Hv H]|[%Hv Hw]])".
    - iDestruct "H" as (after Hstep) "Hw". iExists (Returned tt), after.
      iSplit; first done. iSplit; first done. rewrite reveal_pool. by iExists rw.
    - iExists (Raised (selected_error interp rw)), w.
      iSplit; first by iPureIntro; apply InsertFailed, Hallowed.
      iSplit; first done. rewrite reveal_pool. by iExists (consume_reserve rw).
  Qed.
End ListAPI.
