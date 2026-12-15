From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory SequenceCopies.
From SnakeEyes.CAPI Require Import Unary Indexed Memory Stack Output Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields TruthOps Payload ReserveCells ListCells
  ListSlots ListRegion ListRepeatSlot ListRepeatCode ListRepeatFrame ListRepeatResize
  ListRepeatLoop MemCopyModel RepeatHelpersCode ListRepeatCopy.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition repeat_bytes (a : loc) :=
  (UnOp (CastOp $ IntOp i64) (IntOp size_t)
    ((i2v (void*).(ly_size) size_t) ×{IntOp size_t, IntOp size_t}
      (UnOp (CastOp $ IntOp size_t) (IntOp i64) (use{IntOp i64} (Val a)))))%E.

Section Populate.
  Context `{!refinedcG Σ}.

  Lemma wp_repeat_bytes a x (Φ : val -> iProp Σ) :
    0 < 8 * x ≤ max_int i64 -> number a x -∗
    (∀ v, ⌜val_to_Z v i64 = Some (8*x)%Z⌝ -∗ number a x -∗ Φ v) -∗
    WP repeat_bytes a {{ Φ }}.
  Proof.
    iIntros (Hx) "Ha Hnext". iDestruct "Ha" as (v [Ha Hv]) "Ha".
    change (0 < 8*x ≤ 2^63-1) in Hx.
    rewrite /repeat_bytes. iApply wp_operand. iApply wp_right_operand. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_integer_cast _ _ _ _ _ Hv); first (change (0 ≤ x ≤ 2^64-1); lia).
    iIntros (u Hu). iApply (wp_int_arithop _ _ _ _ 8 x (8*x)); [done|done|done| |].
    { change (0 ≤ 8*x ≤ 2^64-1). lia. }
    iIntros (r Hr). iNext.
    iApply (wp_integer_cast _ _ (8*x)); [by eapply val_to_of_Z| |].
    { change (-2^63 ≤ 8*x ≤ 2^63-1). lia. }
    iIntros (w Hw). iApply ("Hnext" with "[] [Ha]"); first done. iExists v. by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The output header already records len*n. Only the old prefix
     is initialized. Re-read ob_item after realloc, visit each original
     item exactly once, then publish all bytes via the inline helper. *)
  Lemma repeat_populate_slots l copy p base (xs : list loc) n cap Φ :
    let len := Z.of_nat (length xs) in
    signed_blocks token -> 0 < len -> 1 < n -> len*n ≤ cap ->
    fntbl_entry (rl_copy l) (impl__Py_memory_repeat copy) -∗ fntbl_entry copy memcpy_body -∗
    list_items p base -∗ list_slots token base xs cap -∗
    repeat_adds l xs n
      (list_items p base -∗ list_slots token base (repeat_items n xs) cap -∗
       repeat_success l p Φ) -∗
    repeat_populate l p len n Φ.
  Proof.
    intros len Hlimit Hlen Hn Hcap.
    iIntros "Hrepeat Hcopy Hitems Hslots Hadd".
    iDestruct (list_capacity_bound _ _ _ _ Hlimit with "Hslots") as %Hfit.
    iIntros (f) "[%Ha Ha] Hb Hi Ho Hit Hj".
    iPoseProof (read_local _ p Ha) as "#Hself".
    iPoseProof (read_list_items _ _ _ base with "Hself") as "#Hread".
    repetition_jump. wps_bind. iApply ("Hread" with "[$Ha $Hitems]"). iIntros "[Ha Hitems]".
    iApply (wps_store _ _ _ PtrOp with "Hit"); first apply val_of_loc_n_length.
    iIntros (Hit) "Hit". wps_bind.
    iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hj"); first done.
    iIntros (Hj) "Hj".
    iApply (wps_repeat_loop token l f base [] xs cap n len _ _ Hn ltac:(nia) eq_refl
      with "[$Hit] [Hj] Hb Hi Hslots Hadd"); first done.
    { iExists (i2v 0 i64). by iFrame. }
    iIntros "[_ Hit] Hj Hb Hi Hslots Hnext".
    repetition_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_ptr_local _ _ _ Hit with "Hit"). iIntros "Hit".
    iApply (wp_cast_loc _ _ base); first apply val_to_of_loc. iNext.
    iApply (wp_repeat_bytes _ (len*n) _ ltac:(nia) with "Ho"). iIntros (dv Hd) "Ho".
    iApply (wp_repeat_bytes _ len _ ltac:(nia) with "Hi"). iIntros (sv Hs) "Hi".
    iPoseProof (wp_repeat_slots token (rl_copy l) copy base dv sv xs cap n
      Hlen Hn Hcap Hd Hs with "Hrepeat Hcopy Hslots") as "Hrun".
    iApply (wp_wand with "Hrun"). iIntros (r) "Hslots".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
    iPoseProof (forget_pointer _ _ Hit with "Hit") as "Hit".
    iPoseProof (number_layout with "Ho") as "Ho".
    iApply (repetition_close _ _ _ len n with "[$Ha $Hb $Hi $Ho $Hit $Hj]"); first done.
    iRight. iSplit; first done. by iApply ("Hnext" with "Hitems Hslots").
  Qed.
End Populate.
