From iris.algebra Require Import gmultiset.
From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction Operators
  Sequence SequenceStorage SequenceCopies SequenceProducts SequenceDispatch.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Indexed Reference Sequence Memory.
From SnakeEyes.CPython Require Import ReferenceCounts ReleaseCounts ReservePool
  ReferenceCode ReferenceWrappers Retain ListRows ListRuntime ListSetRelease ListRetain
  ListRepeatSlot ListRepeatModel ListRepeatReturn ListDeleteCounts ListRepeatClear
  ListClearFrame ListResizeFrame ListCells RepeatProbe ListRepeatFrame ListRepeatGuard
  ListRepeatReserve ListRepeatRoute ListRepeatCode ListRoots
  SizeDispatch SequenceCheck ListSlots ListRegion ListGrowthRound MemoryGC MemCopyModel
  RepeatHelpersCode ReleaseCode BulkCounts ListRepeatResize ListRepeatLoop ListRepeatCopy ListRepeatPopulate
  ListRepeatApi ListRepeatCounts ListRepeatCommit.


Local Open Scope Z_scope.

Lemma repeat_items_map {A B} (f : A -> B) xs n :
  f <$> repeat_items n xs = repeat_items n (f <$> xs).
Proof.
  rewrite /repeat_items. induction (Z.to_nat n) as [|k IH]; first done.
  cbn [copies]. by rewrite fmap_app IH.
Qed.

Section Populate.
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

  Local Notation open_at := (list_open_at token γ η ptr outside resident).
  Local Notation extension :=
    (repeat_extension_at token γ η ptr outside resident reserve effects empty other).

  Definition repeat_bulk l check copy : iProp Σ :=
    (fntbl_entry (rl_add l) (impl__Py_RefcntAdd check) ∗
     fntbl_entry check impl_snakeeyes_immortal_bit ∗
     fntbl_entry (rl_copy l) (impl__Py_memory_repeat copy) ∗
     fntbl_entry copy memcpy_body)%I.

  Lemma populate_list l check copy w roots x header items n base cap flags pool :
    let len := Z.of_nat (length items) in
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    feature flags (1 ≪ 25) = true ->
    signed_blocks token -> 0 < len -> 1 < n -> len*n ≤ max_int i64 -> len*n ≤ cap ->
    budgeted_items outside (sequence_heap w) roots items (Z.to_nat (n-1)) ->
    repeat_bulk l check copy -∗ repeat_retain l -∗ receiver (ptr x) x -∗
    open_at roots w x header items -∗ reserve pool None -∗
    object_type (ptr x) (ptr (sequence_class header)) -∗
    type_flags (ptr (sequence_class header)) flags -∗
    list_header (ptr x) base (len*n) cap -∗ list_slots token base (ptr <$> items) cap -∗
    repeat_populate l (ptr x) len n
      (output (ptr x) x (combine_sequence ops InPlace x (RepeatBy n) w)).
  Proof.
    intros len Hrow Hclass Hflag Hsigned Hlen Hn Hfit Hcap Hbudget.
    iIntros "(Hadd & Hcheck & Hrepeat & Hcopy) Hnew Hp Hstate Hpool Htype Hflags
      (Hlen & Hcap & Hitems) Hslots".
    iDestruct "Hstate" as "(%Hresident & Hseq & Hcounts & Hupper & Hpub & Hrest)".
    iDestruct (published_live with "Hseq Hpub") as %Hlive.
    unfold len. rewrite -(length_fmap ptr items).
    have Hlen' : 0 < Z.of_nat (length (ptr <$> items)) by rewrite length_fmap.
    have Hcap' : Z.of_nat (length (ptr <$> items)) * n ≤ cap by rewrite length_fmap.
    iApply (repeat_populate_slots token l copy (ptr x) base (ptr <$> items) n cap _
      Hsigned Hlen' Hn Hcap'
      with "Hrepeat Hcopy Hitems Hslots").
    iApply (repeat_adds_run ptr outside l check w roots items n _ Hn Hlive Hbudget
      with "Hadd Hcheck Hcounts Hupper").
    iIntros "Hcounts Hupper Hitems Hslots".
    iApply (repeat_finish token γ η ptr outside resident reserve effects empty other
      l w roots pool x header items n Hrow Hclass Hn Hfit Hresident
      with "Hnew Hp Hseq Hpub Hcounts Hupper Hrest [Htype Hflags Hlen Hcap Hitems Hslots] Hpool").
    iExists base, cap, flags. rewrite repeat_items_map repeat_size Z.max_l; last lia.
    iEval (rewrite length_fmap Z.mul_comm) in "Hlen". rewrite /list_header. by iFrame.
  Qed.

  Definition repeat_growth_code env r l check copy : iProp Σ :=
    (⌜rl_resize l = resize_api r ∧ resize_error r = rl_oom l⌝ ∗
      resize_entries env r ∗ realloc_api (aligned_ticket token) MemDomain (resize_realloc r) ∗
      repeat_exhausted effects reserve l ∗ repeat_bulk l check copy)%I.

  (* Both allocator failure and a byte count beyond the signed limit
     leave the source row intact. A successful allocation returns the
     original initialized prefix, possibly at a new address. *)
  Lemma repeat_positive env r l check copy w roots x header items n :
    payloads w !! x = Some (header, Published ListPayload items) ->
    sequence_class header = family_class effects ListPayload ->
    signed_blocks token -> 0 < Z.of_nat (length items) -> 1 < n ->
    Z.of_nat (length items) * n ≤ max_int i64 ->
    (8 * (Z.of_nat (length items) * n) ≤ max_int i64 ->
      budgeted_items outside (sequence_heap w) roots items (Z.to_nat (n-1))) ->
    repeat_growth_code env r l check copy -∗ extension roots l w x header items n.
  Proof.
    iIntros (Hrow Hclass Hsigned Hlen Hn Hfit Hbudget)
      "(%Hlink & Hresize & Hmem & Hoom & Hbulk)".
    iIntros (pool) "Hnew Hp Hstate Hentry Hpool".
    destruct Hlink as [Hapi Herror].
    iDestruct "Hentry" as (base cap flags Hflag) "(Htype & Hflags & Hheader & Hslots)".
    set R := (∃ next err, ⌜on_build_error effects AllocationFailed w err w⌝ ∗
      reserve next (Some err))%I.
    have Hprod : 0 < Z.of_nat (length (ptr <$> items))*n ≤ max_int i64.
    { rewrite length_fmap. nia. }
    rewrite -(length_fmap ptr items).
    iApply (repeat_resize_from_memory token env r l (ptr x) base cap (ptr <$> items) n
      R (reserve pool None) _ Hapi Hn Hprod
      with "Hresize Hmem Hheader Hslots [Hoom Hpool]").
    { iSplit; last done. rewrite /resize_report Herror. by iApply ("Hoom" $! w with "Hpool"). }
    iSplit.
    - iIntros "HR Hheader Hslots". iDestruct "HR" as (next err Herr) "Hpool".
      iFrame "Hp". iExists (Raised err), w. iSplit.
      { iPureIntro. apply (repeat_resize_error _ _ _ _ w x header items n err
          Hrow Hclass); [intros ->; simpl in Hlen; lia|done|done]. }
      iSplit; first by iPureIntro; apply val_to_of_loc.
      iApply (restore_deletion token γ η ptr outside resident reserve w x header items next _
        with "[Hstate] [Htype Hflags Hheader Hslots] Hpool").
      + by iExists roots.
      + iExists base, cap, flags. iEval (rewrite length_fmap) in "Hheader". by iFrame.
    - iIntros (fresh) "Hpool Hheader Hslots".
      have Hroom := resize_capacity_room (Z.of_nat (length items))
        (Z.of_nat (length items)*n) cap ltac:(nia).
      rewrite !length_fmap.
      iDestruct (list_capacity_bound _ _ _ _ Hsigned with "Hslots") as %Hbound.
      specialize (Hbudget ltac:(lia)).
      by iApply (populate_list l check copy w roots x header items n fresh _ flags pool
        Hrow Hclass Hflag Hsigned Hlen Hn Hfit Hroom Hbudget
        with "Hbulk Hnew Hp Hstate Hpool Htype Hflags Hheader Hslots").
  Qed.
End Populate.
