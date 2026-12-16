From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Stack Branch IntBranch Ssize PointerArray.
From SnakeEyes.CPython Require Import Fields Payload ReserveFields ReserveCells Thread
  ListCells IndexedFrame ArrayCopy TupleSlots TupleCollectCode TupleArrayFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Array.
  Context `{!refinedcG Σ}.

  Lemma wps_tuple_fill a f t src frac ys p Φ :
    Z.of_nat (length ys) ≤ max_int i64 ->
    pointer_word (cf_src f) src -∗ number (cf_n f) (length ys) -∗
    cf_i f ↦|it_layout i64| -∗ cf_obj f ↦|void*| -∗
    pointer_word t p -∗ cf_dst f ↦|void*| -∗ tuple_fill a src frac ys p Φ -∗
    WPs Goto "#2" {{ tuple_blocks a f t, tuple_post a f t Φ }}.
  Proof.
    iIntros (Hlen) "Hs Hn Hi Ho [%Ht Ht] Hd (#Hp & Hdst & Hsrc & Hrefs)".
    tuple_jump. wps_bind. rewrite /AddrOf.
    iPoseProof (read_local t p Ht) as "#Hlocal".
    iPoseProof (read_embedded _ _ _ struct_tupleobject "ob_item" ltac:(by eexists)
      with "Hp Hlocal") as "#Hstart".
    iApply ("Hstart" with "Ht"). iIntros "Ht".
    iApply (wps_store _ _ _ PtrOp with "Hd"); first apply val_of_loc_n_length.
    iIntros (Hd) "Hd". wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hi"); first done. iIntros (Hi) "Hi".
    iEval (rewrite inline_start) in "Hdst".
    iApply (wps_copy_loop _ _ _ (tuple_copy_code a f t) _ _ _
      (inline_destination (tuple_start p) (length ys)) [] ys src frac _ _ Hlen eq_refl
      with "Hs [Hd] [Hi] Hn Ho Hsrc Hdst Hrefs").
    { iFrame. done. }
    { iExists (i2v 0 i64). by iFrame. }
    iIntros "(Hi & Ho & Hd & Hs) Hn Hsrc Hdst Htrack".
    iEval (rewrite /= inline_finish) in "Hdst".
    iSpecialize ("Htrack" with "Hsrc Hdst").
    tuple_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    iApply ("Hcast" with "Ht"). iIntros "Ht".
    iApply (wp_wand with "Htrack"). iIntros (v) "HΦ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    wps_bind. iApply ("Hcast" with "Ht"). iIntros "Ht". iApply wps_return.
    iPoseProof (number_layout with "Hn") as "Hn".
    iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
    rewrite /tuple_post /tuple_locals /indexed_post /indexed_locals /=. by iFrame.
  Qed.

  (* The zero case returns the immortal singleton. Only the nonempty
     branch needs tuple allocation, element references and GC tracking. *)
  Theorem wp__PyTuple_FromArray a api src frac ys nv Φ :
    val_to_Z nv i64 = Some (Z.of_nat (length ys)) ->
    fntbl_entry api (array_body a) -∗
    (if decide (ys = []) then
       WP Call (Val (ta_empty a)) [] {{ Φ }}
     else WP Call (Val (ta_alloc a)) [Val nv] {{ tuple_allocation a src frac ys Φ }}) -∗
    WP call_index api src nv {{ Φ }}.
  Proof.
    iIntros (Hnv) "Hapi Hnext".
    iApply (wp_indexed_frame (array_body a) "src" "n" _ _ _ _ _ eq_refl eq_refl Hnv with "Hapi").
    iIntros (s n locals Hs Hn) "Hs Hn Hlocals".
    iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
    destruct locals as [|i [|obj [|t [|d [|? ?]]]]]; try discriminate.
    indexed_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hn Hnv with "Hn"). iIntros "Hn".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ (Z.of_nat (length ys)) 0); [done|done|]. iNext.
    destruct (decide (ys = [])) as [->|Hys].
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump. wps_bind.
      iApply (wp_wand with "Hnext"). iIntros (v) "HΦ". iApply wps_return.
      iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
      iPoseProof (number_layout n 0 with "[Hn]") as "Hn".
      { iExists nv. by iFrame. }
      rewrite /indexed_post. by iFrame.
    - rewrite bool_decide_false; last by destruct ys; [done|rewrite length_cons; lia].
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump. indexed_jump.
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_int_local _ _ _ _ _ Hn Hnv with "Hn"). iIntros "Hn".
      iDestruct "Hlocals" as "(Hi & Ho & Ht & Hd & _)".
      iApply (wp_wand with "Hnext"). iIntros (v) "[[-> HΦ]|Halloc]".
      + iApply (wps_store _ _ _ PtrOp with "Ht"); first apply val_of_loc_n_length.
        iIntros (Ht) "Ht". wps_bind. iApply wp_left_operand.
        iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
        iApply (wp_is_null _ _ (val_to_of_loc NULL_loc)).
        iApply (wps_if _ _ _ _ _ _ _ 1); first done. indexed_jump. iApply wps_return.
        iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
        iPoseProof (forget_pointer _ _ Ht with "Ht") as "Ht".
        iPoseProof (number_layout n (length ys) with "[Hn]") as "Hn".
        { iExists nv. by iFrame. }
        rewrite /indexed_post /indexed_locals /=. by iFrame.
      + iDestruct "Halloc" as (p ->) "Hfill".
        iAssert (loc_in_bounds p 0) as "#Hp".
        { iDestruct "Hfill" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
        iApply (wps_store _ _ _ PtrOp with "Ht"); first apply val_of_loc_n_length.
        iIntros (Ht) "Ht". wps_bind. iApply wp_left_operand.
        iApply (wp_ptr_local _ _ _ Ht with "Ht"). iIntros "Ht".
        iApply (wp_test_nonnull with "Hp"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        indexed_jump. have [_ Hfit] := val_to_Z_in_range _ _ _ Hnv.
        iApply (wps_tuple_fill a (CopyFrame s d i n obj) t src frac ys p Φ Hfit
          with "[$Hs] [Hn] Hi Ho [$Ht] Hd Hfill"); try done.
        iExists nv. by iFrame.
  Qed.
End Array.
