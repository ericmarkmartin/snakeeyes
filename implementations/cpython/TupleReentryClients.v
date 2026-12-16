From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage
  Result OccupiedTuple.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary.
From SnakeEyes.CPython Require Import SequenceCheck ReservePool ListRows ListRuntime
  TupleCollectModel TupleCommit TuplePrivate TupleSetFrame TupleSet TupleFill TuplePublish
  DropContinuation TupleReentry TupleDisplace.
From SnakeEyes.Examples.Construction Require Import Code.

Local Open Scope Z_scope.

Section Client.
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

  Local Notation installed := (installed_row γ η ptr effects).
  Local Notation last := (final_step token γ η ptr outside resident reserve effects).
  Local Notation result := (displaced token γ η ptr outside resident reserve effects).

  Theorem wp_client_displace client e api dealloc w x xs iv i old y flags
      (event : bool -> iProp Σ) :
    val_to_Z iv i64 = Some i -> at_index xs i = Some old ->
    feature flags (1 ≪ 26) = true -> new_tuple_at effects w x ->
    let ys := replace_at xs i y in
    let mid := stage w x ys in
    on_item_release effects old mid mid ->
    fntbl_entry client (impl_client_tuple_fill api) -∗
    tuple_set_entries e api -∗ xdecref_entries (ts_xdec e) dealloc -∗
    type_flags (ptr cls) flags -∗ building x (Some <$> xs) -∗ root γ y -∗ runtime w None -∗
    (last dealloc old mid x ys flags (event true) ∧ event false) -∗
    WP call_three client (ptr x) iv (ptr y) {{ result w x xs i old y flags event }}.
  Proof.
    iIntros (Hi Hhit Hflags Hfresh ys mid Hsame) "Hfn Hapi Hdec Hflags Hb Hy Hw Hnext".
    iApply (wp_forward_three _ _ (IntOp ssize_t) with "Hfn");
      [exact (val_to_Z_length _ _ _ Hi) | exact (mem_cast_id_int _ _ _ Hi) |].
    by iApply (wp_displace token γ η ptr outside resident reserve effects e api dealloc
      w x xs iv i old y flags event Hi Hhit Hflags Hfresh Hsame
      with "Hapi Hdec Hflags Hb Hy Hw Hnext").
  Qed.

  (* If another slot still owns the displaced value, there is no need
     even to supply a deallocator. This includes a self-replacement. *)
  Theorem wp_client_retained client e api dealloc w x xs iv i old y flags :
    val_to_Z iv i64 = Some i -> at_index xs i = Some old ->
    feature flags (1 ≪ 26) = true -> new_tuple_at effects w x ->
    let ys := replace_at xs i y in
    let mid := stage w x ys in
    old ∈ ys -> on_item_release effects old mid mid ->
    fntbl_entry client (impl_client_tuple_fill api) -∗
    tuple_set_entries e api -∗ xdecref_entries (ts_xdec e) dealloc -∗
    type_flags (ptr cls) flags -∗ building x (Some <$> xs) -∗ root γ y -∗ runtime w None -∗
    WP call_three client (ptr x) iv (ptr y) {{ v,
      ⌜v = i2v 0 i32 ∧ Construction.fill model TuplePayload x (Some <$> xs) i y (stage w x xs)
        (Some <$> ys) (Returned tt) mid⌝ ∗ installed x ys flags ∗ runtime mid None }}.
  Proof.
    iIntros (Hi Hhit Hflags Hfresh ys mid Hin Hsame) "Hfn Hapi Hdec Hflags Hb Hy Hw".
    iPoseProof (wp_client_displace client e api dealloc w x xs iv i old y flags
      (λ ran, ⌜ran = false⌝)%I Hi Hhit Hflags Hfresh Hsame
      with "Hfn Hapi Hdec Hflags Hb Hy Hw []") as "H".
    { iSplit; last done. iIntros (Hgone). contradiction. }
    iApply (wp_wand with "H"). iIntros (v) "(-> & Hrow & H)".
    iDestruct "H" as (ran after Hstep) "[Hw ->]".
    destruct Hstep as [Hfill [_ ->]]. by iFrame.
  Qed.

  Corollary wp_client_same_value client e api dealloc w x xs iv i old flags :
    val_to_Z iv i64 = Some i -> at_index xs i = Some old ->
    feature flags (1 ≪ 26) = true -> new_tuple_at effects w x ->
    let ys := replace_at xs i old in
    let mid := stage w x ys in
    on_item_release effects old mid mid ->
    fntbl_entry client (impl_client_tuple_fill api) -∗
    tuple_set_entries e api -∗ xdecref_entries (ts_xdec e) dealloc -∗
    type_flags (ptr cls) flags -∗ building x (Some <$> xs) -∗ root γ old -∗ runtime w None -∗
    WP call_three client (ptr x) iv (ptr old) {{ v,
      ⌜v = i2v 0 i32 ∧ Construction.fill model TuplePayload x (Some <$> xs) i old (stage w x xs)
        (Some <$> ys) (Returned tt) mid⌝ ∗ installed x ys flags ∗ runtime mid None }}.
  Proof.
    intros Hi Hhit Hflags Hfresh ys mid Hsame.
    apply (wp_client_retained client e api dealloc w x xs iv i old old flags
      Hi Hhit Hflags Hfresh); last done.
    eapply index_member. by eapply replacement_visible.
  Qed.
End Client.
