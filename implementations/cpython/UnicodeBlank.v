From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import BufferStorage UnicodeClass UnicodeRecord UnicodeUnit
  UnicodeExtent UnicodePartition UnicodeMemory UnicodeCells.

Local Open Scope Z_scope.

Lemma unit_length c :
  Z.of_nat (ly_size (it_layout (unit_type (class_width c)))) = class_kind c.
Proof. by destruct c. Qed.

Lemma new_next p c j :
  new_end p c (Z.of_nat j) +ₗ ly_size (it_layout (unit_type (class_width c))) =
  new_end p c (Z.of_nat (S j)).
Proof.
  rewrite /new_end !unit_offset shift_loc_assoc unit_length Nat2Z.inj_succ.
  rewrite /class_kind. f_equal. ring.
Qed.

Section Blank.
  Context `{!refinedcG Σ}.

  Lemma blank_cells_from p c count start :
    has_layout_loc p void* ->
    byte_block (new_end p c (Z.of_nat start))
      (count * ly_size (it_layout (unit_type (class_width c)))) -∗
    [∗ list] j ↦ item ∈ replicate count None, unicode_cell p c (start + j)%nat item.
  Proof.
    intros Hp. revert start. induction count as [|count IH]; intros start; first by iIntros.
    rewrite replicate_S big_sepL_cons Nat.add_0_r Nat.mul_succ_l.
    set k := ly_size (it_layout (unit_type (class_width c))).
    rewrite (split_block _ (count * k + k) k ltac:(lia)) Nat.add_sub new_next.
    iIntros "[Hunit Hrest]". iSplitL "Hunit".
    - by iApply (aligned_block _ _ (new_end_aligned p c _ Hp) with "Hunit").
    - iDestruct (IH (S start) with "Hrest") as "Hrest".
      iApply (big_sepL_impl with "Hrest"). iIntros "!>" (j item Hj) "Hitem".
      by rewrite Nat.add_succ_r.
  Qed.

  (* The trailer is excluded by construction, including for a one-unit
     string. No initial value is asserted about the allocation. *)
  Lemma blank_cells p c n :
    has_layout_loc p void* -> 0 ≤ n ->
    new_payload p c n -∗ unicode_cells p c (replicate (Z.to_nat n) None).
  Proof.
    iIntros (Hp Hn) "Hpayload".
    iAssert (loc_in_bounds (new_start p c) 0) as "#Hstart".
    { iDestruct "Hpayload" as (v _) "Hp". by iApply (heap_mapsto_loc_in_bounds_0 with "Hp"). }
    iFrame "Hstart".
    iApply (blank_cells_from p c (Z.to_nat n) O Hp).
    rewrite /new_end unit_offset Z.mul_0_r shift_loc_0 /new_payload.
    have -> : payload_bytes c n = (Z.to_nat n * ly_size (it_layout (unit_type (class_width c))))%nat.
    { apply Nat2Z.inj. rewrite (payload_length _ _ Hn) Nat2Z.inj_mul unit_length Z2Nat.id; lia. }
    done.
  Qed.
End Blank.
