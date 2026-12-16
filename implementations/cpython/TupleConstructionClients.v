From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Result Construction SequenceStorage SequenceProducts.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary Reference.
From SnakeEyes.CPython Require Import Increment SequenceCheck ReservePool ListRuntime ListRetain
  ReferenceCounts Retain ListBuilderClients TupleArrayFrame TupleSupply TupleCreate
  TupleCollectModel TupleCommit TuplePrivate TupleSetFrame TupleFill TuplePublish TupleRows.
From SnakeEyes.Examples.Construction Require Import Code Proof.

Local Open Scope Z_scope.

Section Clients.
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
  Local Notation owned := (counted_owned γ ptr).
  Local Notation building := (private_tuple γ ptr outside effects).
  Local Notation created := (tuple_created token γ η ptr outside resident reserve effects).
  Local Notation result := (tuple_copied token γ η ptr outside resident reserve effects).
  Local Notation cls := (family_class effects TuplePayload).
  Local Notation supply := (tuple_supply ptr outside reserve effects).
  Implicit Types (w : sequence_world Id) (x y : Id).

  Theorem wp_client_tuple_new client e a api w iv n :
    val_to_Z iv i64 = Some n -> 0 < n ->
    fntbl_entry client (impl_client_tuple_new api) -∗
    tuple_new_entries e a api -∗ supply e a w n -∗ runtime w None -∗
    WP Call (Val client) [Val iv] {{ created w n }}.
  Proof.
    iIntros (Hi Hn) "Hfn Hnew Hsupply Hw".
    iApply (wp_forward_scalar _ _ _ _ n with "Hfn"); first done.
    by iApply (wp_tuple_create _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hn with "Hnew Hsupply Hw").
  Qed.

  Theorem wp_client_tuple_fill client e api x slots iv i y flags :
    val_to_Z iv i64 = Some i -> at_index slots i = Some None ->
    feature flags (1 ≪ 26) = true ->
    fntbl_entry client (impl_client_tuple_fill api) -∗
    tuple_fill_entries e api -∗ type_flags (ptr cls) flags -∗ building x slots -∗ root γ y -∗
    WP call_three client (ptr x) iv (ptr y) {{ v, ⌜v = i2v 0 i32⌝ ∗ type_flags (ptr cls) flags ∗
      building x (replace_at slots i (Some y)) }}.
  Proof.
    iIntros (Hi Hslot Hflag) "Hfn Hset Hflags Hb Hy".
    iApply (wp_forward_three _ _ (IntOp ssize_t) with "Hfn");
      [exact (val_to_Z_length _ _ _ Hi) | exact (mem_cast_id_int _ _ _ Hi) |].
    by iApply (wp_tuple_fill γ ptr outside effects e api x slots iv i y flags Hi Hslot Hflag
      with "Hset Hflags Hb Hy").
  Qed.

  Definition singleton_entries client e a s make set retain :=
    (fntbl_entry client (impl_client_tuple_one make set retain) ∗
      tuple_new_entries e a make ∗ tuple_fill_entries s set ∗ list_new_reference retain)%I.

  Local Notation model := (storage_construction effects).
  Local Notation ready := (tuple_ready_world effects).

  Definition tuple_ready_result w (ys : list Id) v :=
    (tuple_new_error token γ η ptr outside resident reserve effects w AllocationFailed v ∨
      ∃ x, ⌜v = val_of_loc (ptr x) ∧ new_tuple_at effects w x ∧
           complete_build model TuplePayload ys w (Returned x) (ready w x ys)⌝ ∗
        tuple_ready_row γ η ptr effects x ys ∗ root γ x ∗ runtime (ready w x ys) None)%I.

  (* A complete tuple already has the contents required by the client
     contract. Its private token and inline cells support the stronger
     publication rule, and are unnecessary for this abstract result. *)
  Lemma tuple_ready_api w ys v :
    tuple_ready_result w ys v -∗
    object_post runtime owned (complete_build model TuplePayload ys w) v.
  Proof.
    iIntros "[[-> Herr]|Hok]".
    - iDestruct "Herr" as (err Herror) "Hw".
      iExists (Raised err), w. iSplit.
      + iPureIntro. exists w. split; last done. apply NoSpace; first lia. done.
      + iFrame "Hw". iPureIntro. apply val_to_of_loc.
    - iDestruct "Hok" as (x [-> [_ Hready]]) "((_ & Hb & _) & Hroot & Hw)".
      iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _].
      iExists (Returned x), (ready w x ys). iSplit; first done. iFrame "Hw".
      iExists (ptr x). iSplit.
      + iPureIntro. split; first apply val_to_of_loc. change (1 ≤ (ptr x).2) in Hlo. lia.
      + by iFrame.
  Qed.

  Lemma publish_tuple_result w ys v :
    tuple_ready_result w ys v ==∗ result w ys v.
  Proof.
    iIntros "[Herr|Hok]"; first by iModIntro; iLeft.
    iDestruct "Hok" as (x [-> [Hfresh _]]) "(Hready & Hroot & Hw)".
    iMod (publish_ready_tuple token γ η ptr outside resident reserve effects with "Hready Hroot Hw")
      as "(Hrow & Hroot & Hw)".
    iEval (rewrite /copied /tuple_ready_world put_again) in "Hw".
    iModIntro. iRight. iExists x. by iFrame.
  Qed.

  (* The generated client promotes the caller's reference only after
     PyTuple_New succeeds. Its private count is one at the assignment.
     The result records the contract's complete private state. *)
  Theorem wp_client_tuple_one_ready client e a s make set retain y flags w :
    feature flags (1 ≪ 26) = true ->
    singleton_entries client e a s make set retain -∗ supply e a w 1 -∗
    type_flags (ptr cls) flags -∗ live_argument receiver (ptr y) (Some y) -∗ runtime w None -∗
    WP call_ptr client (ptr y) {{ v, type_flags (ptr cls) flags ∗
      live_argument receiver (ptr y) (Some y) ∗ tuple_ready_result w [y] v }}.
  Proof.
    iIntros (Hflag) "(Hclient & Hmake & Hset & Hnew) Hsupply Hflags Hy Hw".
    iApply (wp_one_from_calls TuplePayload with "Hclient").
    iPoseProof (wp_tuple_create token γ η ptr outside resident reserve effects e a make w
      (i2v 1 ssize_t) 1 eq_refl ltac:(lia) with "Hmake Hsupply Hw") as "Hcreate".
    iApply (wp_wand with "Hcreate"). iIntros (v) "[[-> Herr]|Hnewtuple]".
    - iExists NULL_loc. iSplit; first by iPureIntro; apply val_to_of_loc. iSplitR; first iApply wp_if_precond_null.
      iLeft. iSplit; first done. iFrame "Hflags Hy". iLeft. by iFrame.
    - iDestruct "Hnewtuple" as (x [-> Hfresh]) "[Hb Hw]".
      iAssert (loc_in_bounds (ptr x) 0) as "#Hbound".
      { iDestruct "Hb" as "(_ & Hb & _)". iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iDestruct (loc_in_bounds_ptr_in_range with "Hbound") as %[Hlo _].
      iExists (ptr x). iSplit; first by iPureIntro; apply val_to_of_loc. iSplitR; first by iApply wp_if_precond_alloc.
      iRight. iSplit; first by iPureIntro; change (1 ≤ (ptr x).2) in Hlo; lia.
      iDestruct "Hnew" as (helper inc) "(Hapi & Href & Hinc)".
      iPoseProof (wp_Py_NewRef runtime receiver owned retain helper inc
        with "Hapi Href Hinc []") as "#Hretain".
      { by iApply list_argument_counts. }
      iApply (wp_wand with "(Hretain Hy Hw)"). iIntros (u) "(%Hu & Hy & Hitem & Hw)".
      iDestruct "Hitem" as (p [Hp Hnz]) "[%Heq Hroot]". subst p. iSplit; first done.
      iPoseProof (wp_tuple_fill γ ptr outside effects s set x (vacant 1) (i2v 0 ssize_t)
        0 y flags eq_refl eq_refl Hflag with "Hset Hflags Hb Hroot") as "Hrun".
      iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (status) "(-> & Hflags & Hb)".
      iMod (prepare_private_tuple token γ η ptr outside resident reserve effects w x [y]
        Hfresh with "Hb Hw") as "(%Hready & Hrow & Hroot & Hw)".
      iModIntro. iFrame "Hflags Hy". iSplit; first done. iRight. iExists x. by iFrame.
  Qed.


  Theorem wp_client_tuple_one_api client e a s make set retain y flags w :
    feature flags (1 ≪ 26) = true ->
    singleton_entries client e a s make set retain -∗ supply e a w 1 -∗
    type_flags (ptr cls) flags -∗ live_argument receiver (ptr y) (Some y) -∗ runtime w None -∗
    WP call_ptr client (ptr y) {{ v, type_flags (ptr cls) flags ∗
      one_post model runtime receiver owned TuplePayload (ptr y) y w v }}.
  Proof.
    iIntros (Hflag) "Hentries Hsupply Hflags Hy Hw".
    iPoseProof (wp_client_tuple_one_ready client e a s make set retain y flags w Hflag
      with "Hentries Hsupply Hflags Hy Hw") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "($ & Hy & Hout)".
    iFrame "Hy". by iApply tuple_ready_api.
  Qed.

  Theorem wp_client_tuple_one client e a s make set retain y flags w :
    feature flags (1 ≪ 26) = true ->
    singleton_entries client e a s make set retain -∗ supply e a w 1 -∗
    type_flags (ptr cls) flags -∗ live_argument receiver (ptr y) (Some y) -∗ runtime w None -∗
    WP call_ptr client (ptr y) {{ v, type_flags (ptr cls) flags ∗
      live_argument receiver (ptr y) (Some y) ∗ result w [y] v }}.
  Proof.
    iIntros (Hflag) "Hentries Hsupply Hflags Hy Hw".
    iPoseProof (wp_client_tuple_one_ready client e a s make set retain y flags w Hflag
      with "Hentries Hsupply Hflags Hy Hw") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (v) "(Hflags & Hy & Hout)".
    iMod (publish_tuple_result with "Hout") as "Hout". iModIntro. by iFrame.
  Qed.
End Clients.
