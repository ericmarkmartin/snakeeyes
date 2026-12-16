From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage
  Result OccupiedTuple.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary.
From SnakeEyes.CPython Require Import SequenceCheck ReservePool ListRows ListRuntime
  TupleCollectModel TupleCommit TuplePrivate TupleSetFrame TupleSet TupleFill TuplePublish
  DropContinuation TupleReentry.

Local Open Scope Z_scope.

Section Replace.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable reserve : reserve_world -> option loc -> iProp Σ.
  Local Notation runtime := (list_runtime token γ η ptr outside resident reserve).
  Variable effects : sequence_effects Id loc.
  Local Notation rows := (list_rows token γ η ptr).
  Local Notation zero := (dying γ η ptr outside resident reserve rows).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation ready := (tuple_ready_row γ η ptr effects).
  Local Notation building := (private_tuple γ ptr outside effects).
  Local Notation stage := (OccupiedTuple.complete effects).
  Local Notation model := (storage_construction effects).
  Implicit Types (w mid : sequence_world Id) (x old y : Id) (xs ys : list Id) (flags : Z).

  Definition installed_row x ys flags :=
    (type_flags (ptr cls) flags ∗ ready x ys ∗ root γ x)%I.

  (* The release may mutate the rest of the graph. The ready tuple
     remains readable, with one root and its new slot contents. *)
  Definition final_step dealloc old mid x ys flags (event : iProp Σ) :=
    (⌜old ∉ ys⌝ -∗ installed_row x ys flags -∗ zero old mid None -∗
      WP call_ptr dealloc (ptr old) {{ _, ∃ after,
        ⌜on_item_release effects old mid after⌝ ∗ installed_row x ys flags ∗
        runtime after None ∗ event }})%I.

  Definition displaced w x xs i old y flags (event : bool -> iProp Σ) (v : val) :=
    let ys := replace_at xs i y in
    let mid := stage w x ys in
    (⌜v = i2v 0 i32⌝ ∗ installed_row x ys flags ∗ ∃ (ran : bool) after,
      ⌜fill model TuplePayload x (Some <$> xs) i y (stage w x xs)
         (Some <$> ys) (Returned tt) after ∧
        on_item_release effects old mid after ∧
        (if ran then old ∉ ys else after = mid)⌝ ∗
      runtime after None ∗ event ran)%I.

  (* The input builder still owns roots for all of its occupied slots.
     Immediately after the write, install the new graph row, exchange
     those roots for tuple edges and leave the old root for XDECREF. *)
  Theorem wp_displace e api dealloc w x xs iv i old y flags (event : bool -> iProp Σ) :
    val_to_Z iv i64 = Some i -> at_index xs i = Some old ->
    feature flags (1 ≪ 26) = true -> new_tuple_at effects w x ->
    let ys := replace_at xs i y in
    let mid := stage w x ys in
    on_item_release effects old mid mid ->
    tuple_set_entries e api -∗ xdecref_entries (ts_xdec e) dealloc -∗
    type_flags (ptr cls) flags -∗ building x (Some <$> xs) -∗ root γ y -∗ runtime w None -∗
    (final_step dealloc old mid x ys flags (event true) ∧ event false) -∗
    WP call_three api (ptr x) iv (ptr y) {{ displaced w x xs i old y flags event }}.
  Proof.
    iIntros (Hiv Hi Hflag Hfresh ys mid Hsame) "Hapi Hdec Hflags Hb Hy Hw Hnext".
    iApply (wp_tuple_replace γ ptr outside effects e api x _ iv i _ y flags _
      Hiv (slot_at _ _ _ Hi) Hflag with "Hapi Hflags Hb Hy").
    iIntros "Hflags Hb Hold". iEval (rewrite replace_full) in "Hb".
    iApply fupd_wp.
    iMod (prepare_private_tuple token γ η ptr outside resident reserve effects w x ys Hfresh
      with "Hb Hw") as "(_ & Hready & Hroot & Hw)".
    iAssert (⌜items_live mid ys⌝)%I as %Hlive.
    { iDestruct "Hready" as "[Hfact _]".
      iDestruct "Hw" as (roots pool _) "[Hs _]".
      iDestruct (payload_live with "Hs Hfact") as %Hslots. iPureIntro. by apply full_slots_live. }
    have Hcommit := commit_then_drop effects w x xs i old y.
    iModIntro. iApply (wp_drop_cont γ η ptr outside resident reserve rows (ts_xdec e)
      dealloc old mid None _ with "Hdec Hold Hw").
    iSplit.
    - iIntros "Hdying".
      iDestruct (ready_while_dying with "Hready Hdying") as %(_ & _ & Hgone).
      iDestruct "Hnext" as "[Hdie _]".
      iPoseProof ("Hdie" with "[] [$Hflags $Hready $Hroot] Hdying") as "H"; first done.
      iApply (wp_wand with "H"). iIntros (v) "H".
      iDestruct "H" as (after Hrelease) "(Hready & Hw & Hevent)".
      iSplit; first done. iFrame "Hready". iExists true, after. iFrame "Hw Hevent".
      iPureIntro. split; last done. exact (Hcommit after Hi Hlive Hrelease).
    - iIntros "Hw". iDestruct "Hnext" as "[_ Hevent]".
      iSplit; first done. iSplitL "Hflags Hready Hroot"; first by iFrame.
      iExists false, mid. iFrame "Hw Hevent".
      iPureIntro. split; last done. exact (Hcommit mid Hi Hlive Hsame).
  Qed.
End Replace.
