From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import ListRuntime ListRuntimeAddresses GCTrackFrame NoMemoryGuard
  ReserveState ReserveHeap TupleCollectModel TupleCommit TupleRows TupleResult TupleListApi TupleClients
  TupleReserve TupleCachedClients.
From SnakeEyes.Examples.Collections Require Import Code.

Section Addresses.
  Context `{Countable Id}.
  Variable ptr : Id -> loc.
  Implicit Types (w : sequence_world Id) (x y : Id).

  (* A cache hit fixes exactly one unused address. Other absent
     identities have no cells in the current representation, so it is
     sound to map them to NULL for this call. *)
  Definition cache_addresses w x y :=
    if decide (y = x) then ptr y else
      if sequence_heap w !! y is Some (Some _) then ptr y else NULL_loc.

  Lemma cache_address w x : cache_addresses w x x = ptr x.
  Proof. by rewrite /cache_addresses decide_True. Qed.

  Lemma cache_existing w x : addresses_agree w ptr (cache_addresses w x).
  Proof.
    intros y [d Hy]. rewrite /object_at in Hy.
    by rewrite /cache_addresses Hy; destruct (decide _).
  Qed.

  Lemma cache_extended (effects : sequence_effects Id loc) w x ys :
    addresses_agree (copied effects w TuplePayload x ys) (cache_addresses w x) ptr.
  Proof.
    intros y [entry Hy]. rewrite /cache_addresses.
    destruct (decide (y = x)) as [|Hne]; first done.
    rewrite /object_at /copied /put_payload /= lookup_insert_ne // in Hy.
    by rewrite Hy.
  Qed.

  Lemma cache_selected w x y :
    sequence_heap w !! y = None -> cache_addresses w x y ≠ NULL_loc -> y = x.
  Proof.
    intros Hy. rewrite /cache_addresses Hy. destruct (decide (y = x)); done.
  Qed.
End Addresses.

Section Exact.
  Context `{Countable Id, !refinedcG Σ, !objectsG Σ Id, !ghost_mapG Σ Id (sequence_entry Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable γ : object_names.
  Variable η : gname.
  Variable ptr : Id -> loc.
  Variable outside : Id -> nat.
  Variable resident : Id -> Prop.
  Variable effects : sequence_effects Id loc.
  Variable env : oom_env.
  Variable track : track_env.
  Variable d : reserve_env.
  Variable t interp error_class mt : loc.
  Local Notation heap := (reserve_heap env track d t interp error_class mt).
  Local Notation runtime := (λ addr, list_runtime token γ η addr outside resident heap).
  Local Notation receiver := (list_handle γ ptr resident).
  Local Notation row := (λ addr, tuple_row γ η addr effects).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation hit := (cache_hit track d interp ptr outside effects).
  Implicit Types (w : sequence_world Id) (x y : Id) (ys : list Id).

  (* The nonempty bucket proof supplies no allocation or error
     routine. It works for this refinement of the build relation. *)
  Definition cached_effects : sequence_effects Id loc :=
    {| family_class := family_class effects;
       on_index_error := on_index_error effects;
       on_build_error := λ _ _ _ _, False;
       on_item_release := on_item_release effects;
       tuple_is_shared := tuple_is_shared effects |}.

  Lemma cache_context cache e a w n x :
    hit cache e a w n x -∗
    cache_hit track d interp (cache_addresses ptr w x) outside cached_effects cache e a w n x.
  Proof.
    iIntros "Hhit".
    iAssert (⌜is_class (sequence_heap w) cls⌝)%I as %Hclass.
    { iDestruct "Hhit" as (next k helper (_ & _ & _ & [_ Hclass] & _)) "_". done. }
    have Hcls := cache_existing ptr w x cls (live_class _ _ Hclass).
    rewrite /cache_hit cache_address. change (family_class cached_effects TuplePayload) with cls.
    rewrite -Hcls. done.
  Qed.

  Lemma tuple_row_readdress alt w x ys :
    addresses_agree w alt ptr -> row alt x ys -∗ runtime alt w None -∗
    row ptr x ys ∗ runtime ptr w None.
  Proof.
    iIntros (Hagree) "[Hpub Htuple] Hw".
    iDestruct (list_runtime_facts with "Hw") as %[Hconsistent Hclosed].
    iAssert (⌜payloads w !! x = Some (fresh_header effects TuplePayload,
      Published TuplePayload ys)⌝)%I as %Hrow.
    { iDestruct "Hw" as (roots pool Hr) "[Hs _]". by iApply (payload_lookup with "Hs Hpub"). }
    destruct (same_sequence_addresses _ _ _ _ _ _ _ Hconsistent Hclosed Hagree Hrow)
      as (Hx & Hcls & Hitems).
    change (alt cls = ptr cls) in Hcls.
    iEval (rewrite /stored_tuple Hx Hcls Hitems) in "Htuple".
    iFrame "Hpub Htuple". by iApply (list_runtime_readdress with "Hw").
  Qed.

  Lemma cache_identity w x y :
    residents_live resident w -> new_tuple_at effects w y ->
    loc_in_bounds (cache_addresses ptr w x y) 32 -∗ ⌜y = x ∧ ¬ resident x⌝.
  Proof.
    iIntros (Hr Hy) "Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hnz _].
    change (1 ≤ (cache_addresses ptr w x y).2)%Z in Hnz. iPureIntro.
    have Hnonnull : cache_addresses ptr w x y ≠ NULL_loc.
    { intros Heq. rewrite Heq in Hnz. done. }
    have Heq := cache_selected ptr w x y (proj1 Hy) Hnonnull. subst y.
    split; first done. intros Hresident. destruct (Hr _ Hresident) as (record & Hrecord).
    rewrite /object_at (proj1 Hy) in Hrecord. discriminate.
  Qed.

  Lemma cache_published w x ys v :
    residents_live resident w ->
    tuple_copied token γ η (cache_addresses ptr w x) outside resident heap cached_effects w ys v -∗
    ⌜v = val_of_loc (ptr x) ∧ new_tuple_at effects w x ∧ ¬ resident x⌝ ∗
    row ptr x ys ∗ root γ x ∗ runtime ptr (copied effects w TuplePayload x ys) None.
  Proof.
    iIntros (Hr) "[[_ (%err & %Hfalse & _)]|Hok]"; first contradiction.
    iDestruct "Hok" as (y [-> Hy]) "(Hrow & Hroot & Hw)".
    iAssert (⌜y = x ∧ ¬ resident x⌝)%I as %[-> Hnr].
    { iDestruct "Hrow" as "(_ & Hb & _)". by iApply (cache_identity w x y Hr Hy with "Hb"). }
    rewrite cache_address. iSplit; first done. iFrame "Hroot".
    by iApply (tuple_row_readdress _ _ _ _ (cache_extended ptr effects w x ys) with "Hrow Hw").
  Qed.

  (* The branch is selected by the actual pointer in the verified
     interpreter bucket. No success assumption is placed on an allocator. *)
  Theorem wp_client_list_tuple_cache_exact cache c client api p source w ys x :
    storage_contents ListPayload w source = Some ys -> ys ≠ [] ->
    fntbl_entry client (impl_client_list_tuple api) -∗ copy_entries c api -∗
    hit cache (cp_alloc c) (cp_array c) w (length ys) x -∗
    receiver p source -∗ runtime ptr w None -∗
    WP call_ptr client p {{ v,
      ⌜v = val_of_loc (ptr x) ∧ new_tuple_at effects w x ∧ ¬ resident x⌝ ∗
      receiver p source ∗ row ptr x ys ∗ root γ x ∗
      runtime ptr (copied effects w TuplePayload x ys) None }}.
  Proof.
    iIntros (Hsource Hys) "Hclient Hcode Hhit Hp Hw".
    iAssert (⌜p = ptr source ∧ live (sequence_heap w) source⌝)%I as %[-> Hlive].
    { iDestruct "Hw" as (roots pool Hr) "[Hseq _]".
      by iApply (list_handle_live _ _ _ _ _ _ _ _ Hr with "Hseq Hp"). }
    iAssert (⌜residents_live resident w⌝)%I as %Hr.
    { by iDestruct "Hw" as "(%roots & %pool & $ & _)". }
    iPoseProof (cache_context with "Hhit") as "Hhit".
    have Hagree := cache_existing ptr w x.
    have Hsame := Hagree source Hlive.
    iPoseProof (list_runtime_readdress _ _ _ _ _ _ _ _ _ _ Hagree with "Hw") as "Hw".
    (* The singleton argument is unused because the payload is nonempty. *)
    iPoseProof (cached_conversion (cache_addresses ptr w x) outside cached_effects x
      env track d t interp error_class mt cache c api w ys x Hys with "Hcode Hhit") as "Hentries".
    iPoseProof (wp_list_to_tuple_rows token γ η (cache_addresses ptr w x) outside resident
      heap cached_effects x c api w source ys Hsource with "Hentries Hw") as "Hrun".
    iApply (wp_forward_ptr with "Hclient"). iEval (rewrite -Hsame) in "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "Hout".
    iEval (rewrite /tuple_result decide_False //) in "Hout".
    iDestruct (cache_published _ x ys v Hr with "Hout") as "[$ Hout]". by iFrame.
  Qed.
End Exact.
