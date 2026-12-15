From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result SequenceStorage Slices.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Reference Slices Status Memory.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ListCounts ListRows ListRuntime ListSetRelease ListDeleteCounts
  NoMemoryGuard GCTrackFrame ReserveState ReserveHeap MemoryGC SizeDispatch SequenceCheck ListCells ListSlots ListResizeFrame
  ListSliceFrame ListSliceDelete ListSliceShrink ListSlicePost ListServices
  ListClearFrame ListClearLoop ListClear.

Local Open Scope Z_scope.

Section Services.
  Context `{Countable Id, !refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Variable model : slice_model (sequence_world Id) Id loc.

  Definition shrink_failure x w :=
    (∃ pool err, ⌜Runtime.Slices.resize_error model x w err w⌝ ∗ reserve pool (Some err))%I.

  Definition shrink_ready r : iProp Σ :=
    (□ ∀ x w pool, reserve pool None -∗
       realloc_api (aligned_ticket token) MemDomain (resize_realloc r) ∗
       (resize_report r (shrink_failure x w) ∧ reserve pool None))%I.
End Services.

Section Reserve.
  Context `{Countable Id, !refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Variable model : slice_model (sequence_world Id) Id loc.

  Lemma reserve_shrink_ready r :
    (∀ x w pool, Runtime.Slices.resize_error model x w (selected_error interp pool) w) ->
    list_services token o c d r -∗
    shrink_ready token (reserve_heap o c d t interp cls mt) model r.
  Proof.
    intros Herror. iIntros "#Hservice !>" (x w pool) "Hpool".
    iDestruct (list_services_ready with "Hservice Hpool") as "[$ Hnext]".
    iSplit; last by iDestruct "Hnext" as "[_ $]".
    iDestruct "Hnext" as "[Hreport _]". iApply (wp_wand with "Hreport").
    iIntros (v) "Hpool". iExists (consume_reserve pool), (selected_error interp pool).
    iSplit; first by iPureIntro; apply Herror. done.
  Qed.
End Reserve.

Section Service.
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
  Variable model : slice_model (sequence_world Id) Id loc.
  Local Notation release := (λ x (_ : option loc), on_item_release effects x).
  Local Notation owned := (counted_owned γ ptr).
  Local Notation drop_api := (decref_spec runtime owned release).
  Local Notation postcondition := (splice_post model runtime receiver true).

  Lemma deletion_ready env r e c w x header pre y post pool base n cap flags :
    arrays model = storage_arrays effects ->
    contents (arrays model) ListPayload w x = Some (pre ++ y :: post) ->
    (∀ z mid after, on_item_release effects z mid after -> cleanup model [z] mid after) ->
    sl_resize e = resize_api r -> cl_xdecref c = sl_xdecref e ->
    n = Z.of_nat (length (pre ++ y :: post)) -> n ≤ max_int i64 ->
    feature flags (1 ≪ 25) = true ->
    resize_entries env r -∗ shrink_ready token reserve model r -∗
    clear_entries c (sl_clear e) -∗ free_api (aligned_ticket token) MemDomain (cl_mem_free c) -∗
    drop_api (sl_xdecref e) -∗ receiver (ptr x) x -∗
    deletion_state token γ η ptr outside resident w x header (pre ++ y :: post) -∗
    reserve pool None -∗ object_type (ptr x) (ptr (sequence_class header)) -∗
    type_flags (ptr (sequence_class header)) flags -∗
    deletion_service token e (ptr x) base n cap (ptr <$> pre) (ptr y) (ptr <$> post)
      (postcondition (ptr x) x (length pre) (Z.of_nat (length pre)+1) None w).
  Proof.
    iIntros (Hmodel Hitems Hcleanup Hapi Hdec Hlen Hlimit Hflag)
      "Hresize Hready Hclear Hfree Hdrop Hp Hstate Hpool Htype Hflags".
    have Hlength : n = Z.of_nat (length ((ptr <$> pre) ++ ptr y :: (ptr <$> post))).
    { by rewrite -fmap_cons -fmap_app length_fmap. }
    rewrite /deletion_service. destruct (decide (n = 1)) as [->|Hmany].
    - have Hzero : pre = [] ∧ post = [].
      { rewrite length_app length_cons in Hlen. rewrite -!length_zero_iff_nil. lia. }
      destruct Hzero as [-> ->]. iIntros "Hheader Hslots".
      iApply (wp_list_clear token c _ _ base [ptr y] cap _
        with "Hclear Hfree Hheader Hslots").
      iIntros "Hheader". iModIntro. cbn [rev app clear_drops]. rewrite Hdec.
      iApply (wp_delete_commit token γ η ptr outside resident reserve effects model
        w x header [] y [] pool _ Hmodel Hitems Hcleanup
        with "Hdrop Hp Hstate [Htype Hflags Hheader] Hpool").
      iExists NULL_loc, 0, flags. iFrame "Htype Hflags Hheader".
      iSplit; first done. iApply list_slots_empty.
    - iDestruct ("Hready" $! x w pool with "Hpool") as "[Hmem Hcase]".
      have Hrange : 1 < n ≤ max_int i64.
      { rewrite length_app length_cons in Hlen. lia. }
      iApply (shrink_from_memory token env r e (ptr x) base n cap
        (ptr <$> pre) (ptr y) (ptr <$> post) _ _ _ Hapi Hlength Hrange
        with "Hresize Hmem Hcase").
      iSplit.
      + iIntros "Hfailure Hheader Hslots".
        iDestruct "Hfailure" as (pool' err Herr) "Hpool".
        iApply (delete_error token γ η ptr outside resident reserve model _ _ _ _ _ _ _ Herr
          with "Hp Hstate [Htype Hflags Hheader Hslots] Hpool").
        iExists base, cap, flags. rewrite -Hlen fmap_app fmap_cons. by iFrame.
      + iIntros (fresh) "Hpool Hheader Hslots".
        iApply (wp_delete_commit token γ η ptr outside resident reserve effects model
          w x header pre y post pool _ Hmodel Hitems Hcleanup
          with "Hdrop Hp Hstate [Htype Hflags Hheader Hslots] Hpool").
        iExists fresh, (ListResizeTarget.adjusted_capacity (n-1) cap), flags. rewrite fmap_app.
        replace (Z.of_nat (length (pre ++ post))) with (n-1)
          by (rewrite length_app; rewrite length_app length_cons in Hlen; lia).
        iFrame. iPureIntro. exact Hflag.
  Qed.
End Service.
