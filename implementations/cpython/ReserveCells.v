From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields GCLinkFields MemoryErrorCode ReserveFields.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Cells.
  Context `{!refinedcG Σ}.

  Definition pointer_word p v : iProp Σ := (⌜has_layout_loc p void*⌝ ∗ p ↦ val_of_loc v)%I.

  Lemma forget_word p v : pointer_word p v -∗ p ↦|void*|.
  Proof. iIntros "[%Hp Hv]". by iApply (forget_pointer with "Hv"). Qed.

  Lemma read_local_member a p sl name :
    has_layout_loc a void* -> is_Some (index_of (sl_members sl) name) ->
    loc_in_bounds p (ly_size sl) -∗
    reads_ptr (a ↦ val_of_loc p) ((!{PtrOp} (Val a)) at{sl} name)%E (p at{sl}ₗ name).
  Proof.
    iIntros (Ha Hname) "#Hb". iPoseProof (read_local a p Ha) as "#Hlocal".
    by iApply (read_embedded _ _ _ _ _ Hname with "Hb Hlocal").
  Qed.

  Lemma read_word P e p v :
    reads_ptr P e p -∗ reads_ptr (P ∗ pointer_word p v) (use{PtrOp} e)%E v.
  Proof.
    iIntros "#Hread !>" (Φ) "(HP & %Hp & Hv) Hnext". wp_bind.
    iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wp_ptr_local _ _ _ Hp with "Hv"). iIntros "Hv".
    by iApply ("Hnext" with "[$HP $Hv]").
  Qed.

  Lemma wps_word P e p v s blocks Φ :
    reads_ptr P e p -∗ P -∗ p ↦|void*| -∗
    (P -∗ pointer_word p v -∗ WPs s {{ blocks, Φ }}) -∗
    WPs (e <-{PtrOp} Val v; s) {{ blocks, Φ }}.
  Proof.
    iIntros "#Hread HP Hspace Hnext". set bytes := val_of_loc v. wps_bind. subst bytes.
    iApply ("Hread" with "HP"). iIntros "HP".
    iApply (wps_store _ _ _ PtrOp with "Hspace"); first apply val_of_loc_n_length.
    iIntros (Hp) "Hv". by iApply ("Hnext" with "HP [$Hv]").
  Qed.

  (* The decrement occurs only after a non-null head was observed.
     The list invariant will give n = 1 + length of the remaining tail. *)
  Lemma wps_reserve_decrement a state n s blocks Φ :
    has_layout_loc a void* -> 1 ≤ n ->
    loc_in_bounds state (ly_size struct__Py_exc_state) -∗
    a ↦ val_of_loc state -∗ signed_cell (reserve_count state) n -∗
    (a ↦ val_of_loc state -∗ signed_cell (reserve_count state) (n - 1) -∗
      WPs s {{ blocks, Φ }}) -∗
    WPs (((!{PtrOp} (Val a)) at{struct__Py_exc_state} "memerrors_numfree") <-{IntOp i32}
      (use{IntOp i32} ((!{PtrOp} (Val a)) at{struct__Py_exc_state} "memerrors_numfree"))
        -{IntOp i32, IntOp i32} (i2v 1 i32); s) {{ blocks, Φ }}.
  Proof.
    iIntros (Ha Hpos) "#Hb Ha Hn Hnext".
    iPoseProof (read_local_member a state struct__Py_exc_state "memerrors_numfree"
      Ha ltac:(by eexists) with "Hb") as "#Hread".
    wps_bind. iApply wp_left_operand.
    iApply (wp_signed_cell with "Hread Ha Hn"). iIntros (v Hv) "Ha Hn".
    have Hdec : (n - 1) ∈ i32.
    { have Hrange := val_to_Z_in_range _ _ _ Hv.
      change (-2147483648 ≤ n ≤ 2147483647) in Hrange.
      change (-2147483648 ≤ n - 1 ≤ 2147483647). lia. }
    iApply (wp_int_arithop _ _ _ _ n 1 (n - 1)); [done|done|done|done|].
    iIntros (u Hu). iNext. have Hval := val_to_of_Z _ _ _ _ Hu.
    by iApply (wps_signed_cell _ _ _ _ _ _ _ _ _ Hval with "Hread Ha Hn Hnext").
  Qed.
End Cells.
