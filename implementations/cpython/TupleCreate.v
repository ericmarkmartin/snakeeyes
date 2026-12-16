From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory Indexed Construction SequenceStorage.
From SnakeEyes.Iris Require Import Ownership SequenceStorage.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Increment ReservePool ReserveFields ListRuntime ListRetain
  ConstantCounts TupleCollectCode TupleArrayFrame TupleAlloc TupleCollectModel TupleSupply
  TupleNewFrame TupleNew TuplePrivate.

Local Open Scope Z_scope.

Section Private.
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
  Local Notation building := (private_tuple γ ptr outside effects).
  Implicit Types (w : sequence_world Id) (x : Id).

  Definition tuple_new_entries e a api :=
    (fntbl_entry api (tuple_new_body a) ∗ fntbl_entry (ta_alloc a) (tuple_alloc_body e))%I.

  Definition tuple_new_error w why v :=
    (⌜v = val_of_loc NULL_loc⌝ ∗ ∃ err, ⌜on_build_error effects why w err w⌝ ∗
      runtime w (Some err))%I.

  Definition tuple_created w n v :=
    (tuple_new_error w AllocationFailed v ∨
      ∃ x, ⌜v = val_of_loc (ptr x) ∧ new_tuple_at effects w x⌝ ∗
        building x (vacant n) ∗ runtime w None)%I.

  Theorem wp_tuple_create e a api w iv n :
    val_to_Z iv i64 = Some n -> 0 < n ->
    tuple_new_entries e a api -∗ tuple_supply ptr outside reserve effects e a w n -∗
    runtime w None -∗ WP Call (Val api) [Val iv] {{ tuple_created w n }}.
  Proof.
    iIntros (Hi Hn) "[Hapi Halloc] Hsupply Hw".
    iDestruct "Hw" as (roots pool Hr) "(Hseq & Hcounts & Hupper & Hrows & Hreserve)".
    iApply (wp_PyTuple_New _ _ _ _ _ Hi with "Hapi"). rewrite decide_False; last lia.
    iPoseProof (wp_tuple_storage ptr outside reserve effects e a iv w n pool Hi Hn
      with "Halloc Hsupply Hreserve") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (v) "[[-> Hfail]|Hnew]".
    - iDestruct "Hfail" as (pool' err Hfail) "Hreserve".
      iLeft. iSplit; first done. iLeft. iSplit; first done. iExists err. iSplit; first done.
      iExists roots, pool'. by iFrame.
    - iDestruct "Hnew" as (p ->) "Hblank".
      iDestruct "Hblank" as (x [-> [Hfresh Hout]])
        "(#Hb & Hlo & Hhi & Htype & Hsize & Hdst & Hsat & Htrack)".
      iRight. iExists (ptr x). iFrame "Hb Hdst". iSplit; first done.
      iIntros "Hclear". iApply (wp_wand with "Htrack"). iIntros (u) "Hreserve".
      iDestruct "Hreserve" as (pool') "Hreserve".
      iRight. iExists x. iSplit; first done.
      iSplitL "Hlo Hhi Htype Hsize Hsat Hclear".
      + by iApply (tuple_vacant _ _ _ _ _ _ Hn Hout
          with "Hb Hlo Hhi Htype Hsize Hsat Hclear").
      + iExists roots, pool'. by iFrame.
  Qed.

  (* Negative sizes execute the line-38 diagnostic in tuple_alloc.
     Its error service decides which concrete exception is installed. *)
  Theorem wp_tuple_bad_size e a api w iv n :
    val_to_Z iv i64 = Some n -> n < 0 ->
    tuple_new_entries e a api -∗
    WP Call (Val (tu_bad e)) [Val (tu_file e); Val (i2v 38 i32)]
      {{ _, ∃ err, ⌜on_build_error effects NegativeSize w err w⌝ ∗ runtime w (Some err) }} -∗
    WP Call (Val api) [Val iv] {{ tuple_new_error w NegativeSize }}.
  Proof.
    iIntros (Hi Hn) "[Hapi Halloc] Hbad".
    iApply (wp_PyTuple_New _ _ _ _ _ Hi with "Hapi"). rewrite decide_False; last lia.
    iApply (wp_tuple_alloc _ _ _ _ _ Hi with "Halloc").
    rewrite /tuple_request decide_True; last done.
    iApply (wp_wand with "Hbad"). iIntros (u) "Hbad". iLeft. iSplit; first done.
    by iSplit.
  Qed.

  (* The runtime's immortal zero-length object is already published.
     Grant its new caller root without changing the saturated word. *)
  Theorem wp_tuple_new_empty a api rt empty w iv :
    val_to_Z iv i64 = Some 0 -> exact_empty effects empty w -> ptr empty = empty_tuple rt ->
    fntbl_entry api (tuple_new_body a) -∗ fntbl_entry (ta_empty a) (impl_tuple_get_empty rt) -∗
    loc_in_bounds rt (ly_size struct_runtime) -∗ low_count (ptr empty) (max_int u32) -∗
    runtime w None -∗
    WP Call (Val api) [Val iv] {{ v, ⌜v = val_of_loc (ptr empty)⌝ ∗
      low_count (ptr empty) (max_int u32) ∗ root γ empty ∗ runtime w None }}.
  Proof.
    iIntros (Hi Hexact Heq) "Hapi Hempty Hrt Hsat Hw".
    iApply (wp_PyTuple_New _ _ _ _ _ Hi with "Hapi").
    iPoseProof (wp_tuple_get_empty with "Hempty Hrt") as "Hrun".
    iApply wp_fupd. iApply (wp_wand with "Hrun"). iIntros (r ->).
    iAssert (⌜live (sequence_heap w) empty⌝)%I as %Hstored.
    { iDestruct "Hw" as (roots pool _) "[[%Hrows _] _]". iPureIntro.
      destruct Hexact as [Hcontents _]. rewrite /storage_contents in Hcontents.
      destruct (payloads w !! empty) as [[h phase]|] eqn:Hrow; last discriminate.
      eexists. by apply Hrows. }
    iPoseProof (list_retain_live token γ η ptr outside resident reserve empty w None Hstored
      with "Hw") as "Hretain".
    iMod (saturated_retain with "Hsat Hretain") as "(Hsat & [_ Hroot] & Hw)".
    iModIntro. iFrame. by rewrite Heq.
  Qed.
End Private.
