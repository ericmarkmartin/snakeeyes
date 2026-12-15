From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields GCLinkFields ReserveCells ReservePop ListFreelist
  ListNewCode ListNewFrame ListNewStart.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition list_free_slot interp i :=
  ((list_freelist interp) at{struct__Py_list_freelist}ₗ "items") offset{void*}ₗ i.

Section Pop.
  Context `{!refinedcG Σ}.

  Lemma wps_decrement_free_count P e p k s blocks Φ :
    1 ≤ k -> reads_ptr P e p -∗ P -∗ signed_cell p k -∗
    (P -∗ signed_cell p (k - 1) -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (e <-{IntOp i32} (use{IntOp i32} e) -{IntOp i32, IntOp i32} (i2v 1 i32);
      s) {{ blocks, Φ }}.
  Proof.
    iIntros (Hpos) "#Hread HP Hk Hnext". wps_bind. iApply wp_left_operand.
    iApply (wp_signed_cell with "Hread HP Hk"). iIntros (v Hv) "HP Hk".
    have Hdec : (k - 1) ∈ i32.
    { have Hrange := val_to_Z_in_range _ _ _ Hv.
      change (-2147483648 ≤ k ≤ 2147483647) in Hrange.
      change (-2147483648 ≤ k - 1 ≤ 2147483647). lia. }
    iApply (wp_int_arithop _ _ _ _ k 1 (k - 1)); [done|done|done|done|].
    iIntros (u Hu). iNext. have Hval := val_to_of_Z _ _ _ _ Hu.
    by iApply (wps_signed_cell _ _ _ _ _ _ _ _ _ Hval with "Hread HP Hk Hnext").
  Qed.

  Lemma wp_freelist_item a interp i p Φ :
    has_layout_loc a void* ->
    loc_in_bounds (list_freelist interp) (ly_size struct__Py_list_freelist) -∗
    a ↦ val_of_loc (list_freelist interp) -∗ signed_cell (list_free_count interp) i -∗
    pointer_word (list_free_slot interp i) p -∗
    (a ↦ val_of_loc (list_freelist interp) -∗ signed_cell (list_free_count interp) i -∗
      pointer_word (list_free_slot interp i) p -∗ Φ (val_of_loc p)) -∗
    WP (use{PtrOp} (((!{PtrOp} (Val a)) at{struct__Py_list_freelist} "items")
      at_offset{void*, PtrOp, IntOp i32}
      (use{IntOp i32} ((!{PtrOp} (Val a)) at{struct__Py_list_freelist} "numfree"))))%E {{ Φ }}.
  Proof.
    iIntros (Ha) "#Hb Ha Hi [%Hp Hitem] Hnext".
    iPoseProof (read_local_member _ _ struct__Py_list_freelist "numfree"
      Ha ltac:(by eexists) with "Hb") as "#Hnum".
    iPoseProof (read_local_member _ _ struct__Py_list_freelist "items"
      Ha ltac:(by eexists) with "Hb") as "#Harray".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hitem") as "#Hslot".
    set rd := (use{IntOp i32} ((!{PtrOp} (Val a)) at{struct__Py_list_freelist} "numfree"))%E.
    wp_bind. subst rd. iApply (wp_signed_cell with "Hnum Ha Hi"). iIntros (v Hv) "Ha Hi".
    set arr := ((!{PtrOp} (Val a)) at{struct__Py_list_freelist} "items")%E.
    wp_bind. subst arr. iApply ("Harray" with "Ha"). iIntros "Ha".
    wp_bind. iApply (wp_ptr_offset with "Hslot"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_ptr_local _ _ _ Hp with "Hitem"). iIntros "Hitem".
    by iApply ("Hnext" with "Ha Hi [$Hitem]").
  Qed.

  (* The selected pointer is read from the slot at the new count.
     Ownership of this slot returns to the pool before the call to
     _Py_NewReference, together with the decremented counter. *)
  Lemma wps_list_reuse e f interp k p (P : iProp Σ) Φ :
    has_layout_loc (ln_free f) void* -> 0 < k ≤ 80 ->
    loc_in_bounds (list_freelist interp) (ly_size struct__Py_list_freelist) -∗
    ln_free f ↦ val_of_loc (list_freelist interp) -∗ ln_op f ↦|void*| -∗
    signed_cell (list_free_count interp) k -∗ pointer_word (list_free_slot interp (k - 1)) p -∗
    (signed_cell (list_free_count interp) (k - 1) -∗
      pointer_word (list_free_slot interp (k - 1)) p -∗
      WP call_ptr (ln_ref e) p {{ _, P }}) -∗
    (⌜has_layout_loc (ln_op f) void*⌝ -∗ ln_op f ↦ val_of_loc p -∗
      ln_free f ↦|void*| -∗ P -∗ WPs Goto "#2" {{ list_new_blocks e f, list_new_post f Φ }}) -∗
    WPs Goto "#8" {{ list_new_blocks e f, list_new_post f Φ }}.
  Proof.
    iIntros (Hc Hk) "#Hb Hc Hop Hk Hitem Href Hnext". list_new_jump.
    iPoseProof (read_local_member _ _ struct__Py_list_freelist "numfree"
      Hc ltac:(by eexists) with "Hb") as "#Hnum".
    iApply (wps_decrement_free_count _ _ _ k _ _ _ ltac:(lia) with "Hnum Hc Hk").
    iIntros "Hc Hk". wps_bind.
    iApply (wp_freelist_item _ _ _ _ _ Hc with "Hb Hc Hk Hitem").
    iIntros "Hc Hk Hitem".
    iApply (wps_store _ _ _ PtrOp with "Hop"); first apply val_of_loc_n_length.
    iIntros (Hop) "Hop".
    iPoseProof ("Href" with "Hk Hitem") as "Hcall".
    iApply (wps_reserve_callback _ _ _ _ _ _ _ Hop with "Hop Hcall"). iIntros "Hop HP".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    by iApply ("Hnext" with "[] Hop Hc HP").
  Qed.
End Pop.
