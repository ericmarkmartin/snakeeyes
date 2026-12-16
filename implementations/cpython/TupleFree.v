From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary PointerArray.
From SnakeEyes.CPython Require Import Payload GCLinkFields ReserveCells RecursionBudget Thread
  ThreadGet TupleArrayFrame TupleFreeCode TupleFreeFrame TupleFreeStart TupleFreeBudget
  TupleFreeLoop TupleFreeStorage TupleFreeReturn.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.

  Definition drop_exit t b (Φ : val -> iProp Σ) :=
    (signed_cell (remaining_address t) (b-1) ∗ pointer_word (later_address t) NULL_loc ∗
      (signed_cell (remaining_address t) b -∗ pointer_word (later_address t) NULL_loc -∗
        Φ VOID))%I.

  Definition drop_action e p xs S (Φ : val -> iProp Σ) :=
    (WP call_ptr (td_untrack e) p {{ _,
      ∃ tls t b, ⌜50 < b⌝ ∗ current_entries (td_get e) tls ∗
        loc_in_bounds t (ly_size struct__ts) ∗ thread_cell tls t ∗
        signed_cell (remaining_address t) b ∗
        (thread_cell tls t -∗ signed_cell (remaining_address t) (b-1) -∗
          release_slots (td_xdec e) xs (S -∗ pointer_array (tuple_start p) 1 xs -∗
            dispose_tuple e p (drop_exit t b Φ))) }})%I.

  (* Positive sizes on the immediate Py_TRASHCAN path. Neither the
     thread budget nor any global cache resources are hidden from
     reentrant element destructors. The two reads of size agree since
     the tuple is private from the time it reaches zero references. *)
  Theorem wp_tupledealloc_from e p xs S Φ :
    xs ≠ [] -> fntbl_entry (td_self e) (drop_body e) -∗
    reads_size S (call_ptr (td_size e) p) (length xs) -∗
    loc_in_bounds p (ly_size struct_tupleobject) -∗
    S -∗ pointer_array (tuple_start p) 1 xs -∗ drop_action e p xs S Φ -∗
    WP call_ptr (td_self e) p {{ Φ }}.
  Proof.
    iIntros (Hxs) "Hfn #Hsize #Hp HS Hxs Haction".
    have Hn : 0 < Z.of_nat (length xs) by destruct xs; [done|cbn; lia].
    iApply (wp_drop_frame with "Hfn"). iIntros (f Ha) "Ha Hi Hthr".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hsize") as "#Hread".
    iApply (wps_drop_untrack _ _ _ _ _ _ _ Ha Hn with "Hread Ha HS Haction").
    iIntros "Ha HS (%tls & %t & %b & %Hb & #Hget & #Ht & Htls & Hb & Hrelease)".
    iApply (wps_drop_enter _ _ _ _ _ _ Hb with "Hget Ht Htls Hb Hthr").
    iIntros (Hthr Hrange) "Hthr Htls Hb".
    iPoseProof ("Hrelease" with "Htls Hb") as "Hrelease".
    iApply (wps_drop_init _ _ _ (Z.of_nat (length xs)) _ _ _ ltac:(lia) with "Hread [$Ha $HS] Hi").
    iIntros "[Ha HS] Hi".
    iApply (wps_drop_loop e f p xs xs [] _ _ Ha ltac:(by rewrite app_nil_r)
      with "Hp Ha Hi Hxs Hrelease"). iIntros "Ha Hi Hxs Hdispose".
    iApply (wps_dispose_tuple _ _ _ _ _ Ha with "Ha (Hdispose HS Hxs)").
    iIntros "Ha (Hb & Hlater & Hdone)".
    by iApply (wps_drop_return _ _ _ _ _ Hthr Hrange with "Ht Hthr Ha Hi Hb Hlater Hdone").
  Qed.

  Corollary wp_tupledealloc e p xs Φ :
    xs ≠ [] -> fntbl_entry (td_self e) (drop_body e) -∗
    fntbl_entry (td_size e) impl_Py_SIZE -∗
    loc_in_bounds p (ly_size struct_tupleobject) -∗
    var_size p (length xs) -∗ pointer_array (tuple_start p) 1 xs -∗
    drop_action e p xs (var_size p (length xs)) Φ -∗
    WP call_ptr (td_self e) p {{ Φ }}.
  Proof.
    iIntros (Hxs) "Hfn Hlen Hp HS Hxs Haction".
    iApply (wp_tupledealloc_from _ _ _ _ _ Hxs with "Hfn [Hlen] Hp HS Hxs Haction").
    by iApply (read_Py_SIZE with "Hlen").
  Qed.
End Drop.
