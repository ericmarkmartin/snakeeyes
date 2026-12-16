From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary Ternary Reference.
From SnakeEyes.CPython Require Import Increment SequenceCheck ReservePool ListRuntime ListRetain
  ReferenceCounts Retain ListBuilderClients TupleArrayFrame TupleSupply TupleCreate
  TuplePrivate TupleSetFrame TupleFill TuplePublish TupleRows.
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

  (* The generated client promotes the caller's reference only after
     PyTuple_New succeeds. Its private count is one at the assignment.
     Publish the complete row before returning to the caller. *)
  Theorem wp_client_tuple_one client e a s make set retain y flags w :
    feature flags (1 ≪ 26) = true ->
    singleton_entries client e a s make set retain -∗ supply e a w 1 -∗
    type_flags (ptr cls) flags -∗ live_argument receiver (ptr y) (Some y) -∗ runtime w None -∗
    WP call_ptr client (ptr y) {{ v, type_flags (ptr cls) flags ∗
      live_argument receiver (ptr y) (Some y) ∗ result w [y] v }}.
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
      iMod (publish_private_tuple token γ η ptr outside resident reserve effects w x [y]
        Hfresh with "Hb Hw") as "(Hrow & Hroot & Hw)".
      iModIntro. iFrame "Hflags Hy". iSplit; first done. iRight. iExists x. by iFrame.
  Qed.
End Clients.
