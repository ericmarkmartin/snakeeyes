From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import TruthOps.

Local Open Scope Z_scope.

Inductive unicode_width := ByteWidth | ShortWidth | LongWidth.

Definition unit_kind width :=
  match width with ByteWidth => 1 | ShortWidth => 2 | LongWidth => 4 end.

Definition unit_type width :=
  match width with ByteWidth => u8 | ShortWidth => u16 | LongWidth => u32 end.

Definition unit_address base width i := base offset{it_layout (unit_type width)}ₗ i.

Lemma unit_offset base width i : unit_address base width i = base +ₗ (unit_kind width * i).
Proof. by destruct width. Qed.

Definition unit_expr (data index : loc) width :=
  (use{IntOp (unit_type width)}
    ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val data)))
      at_offset{it_layout (unit_type width), PtrOp, IntOp i64}
        (use{IntOp i64} (Val index))))%E.

Section Unit.
  Context `{!refinedcG Σ}.

  Definition code_unit base width i c :=
    (let addr := unit_address base width i in
      ⌜has_layout_loc addr (it_layout (unit_type width))⌝ ∗
      ∃ q v, ⌜val_to_Z v (unit_type width) = Some c⌝ ∗ addr ↦{q} v)%I.

  (* A reversible loan keeps the original fraction and byte contents
     available to later readers, including equal-width comparisons. *)
  Definition unit_loan (P : iProp Σ) base width i c :=
    (let addr := unit_address base width i in
      P -∗ ⌜has_layout_loc addr (it_layout (unit_type width))⌝ ∗
      ∃ q v, ⌜val_to_Z v (unit_type width) = Some c⌝ ∗ addr ↦{q} v ∗
        (addr ↦{q} v -∗ P))%I.

  Lemma code_unit_loan base width i c :
    ⊢ unit_loan (code_unit base width i c) base width i c.
  Proof.
    iIntros "(%Haddr & %q & %v & %Hv & Hunit)". iSplit; first done.
    iExists q, v. iFrame. iSplit; first done.
    iIntros "Hunit". iSplit; first done. iExists q,v. by iFrame.
  Qed.

  Lemma wp_code_unit_from d j base width iv i c (P : iProp Σ) (Φ : val -> iProp Σ) :
    has_layout_loc d void* -> has_layout_loc j (it_layout i64) -> val_to_Z iv i64 = Some i ->
    unit_loan P base width i c -∗ d ↦ val_of_loc base -∗ j ↦ iv -∗ P -∗
    (∀ v, ⌜val_to_Z v (unit_type width) = Some c⌝ -∗
      d ↦ val_of_loc base -∗ j ↦ iv -∗ P -∗ Φ v) -∗
    WP unit_expr d j width {{ Φ }}.
  Proof.
    iIntros (Hd Hj Hi) "Hloan Hd Hj HP Hnext".
    iDestruct ("Hloan" with "HP") as "(%Haddr & %q & %v & %Hv & Haddr & Hclose)".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Haddr") as "#Hbound".
    rewrite /unit_expr. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hj Hi with "Hj"). iIntros "Hj".
    wp_bind. iApply (wp_ptr_local _ _ _ Hd with "Hd"). iIntros "Hd".
    wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    wp_bind. iApply (wp_ptr_offset _ _ base _ _ i with "Hbound"); [apply val_to_of_loc|done|].
    iNext. iApply (wp_deref with "Haddr");
      [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Haddr". rewrite (mem_cast_id_int _ _ _ Hv).
    by iApply ("Hnext" with "[] Hd Hj (Hclose Haddr)").
  Qed.

  Lemma wp_widen_unit_from d j base width iv i c (P : iProp Σ) (Φ : val -> iProp Σ) :
    has_layout_loc d void* -> has_layout_loc j (it_layout i64) -> val_to_Z iv i64 = Some i ->
    unit_loan P base width i c -∗ d ↦ val_of_loc base -∗ j ↦ iv -∗ P -∗
    (∀ v, ⌜val_to_Z v u32 = Some c⌝ -∗
      d ↦ val_of_loc base -∗ j ↦ iv -∗ P -∗ Φ v) -∗
    WP UnOp (CastOp (IntOp u32)) (IntOp (unit_type width)) (unit_expr d j width) {{ Φ }}.
  Proof.
    iIntros (Hd Hj Hi) "Hloan Hd Hj Hunit Hnext". iApply wp_operand.
    iApply (wp_code_unit_from _ _ _ _ _ _ _ _ _ Hd Hj Hi with "Hloan Hd Hj Hunit").
    iIntros (v Hv) "Hd Hj Hunit". iApply (wp_integer_cast _ _ _ _ _ Hv).
    { have H := val_to_Z_in_range _ _ _ Hv.
      change (0 ≤ c ≤ 4294967295). destruct width.
      - change (0 ≤ c ≤ 255) in H. lia.
      - change (0 ≤ c ≤ 65535) in H. lia.
      - done. }
    iIntros (w Hw). by iApply ("Hnext" with "[] Hd Hj Hunit").
  Qed.

  Lemma wp_code_unit d j base width iv i c (Φ : val -> iProp Σ) :
    has_layout_loc d void* -> has_layout_loc j (it_layout i64) -> val_to_Z iv i64 = Some i ->
    d ↦ val_of_loc base -∗ j ↦ iv -∗ code_unit base width i c -∗
    (∀ v, ⌜val_to_Z v (unit_type width) = Some c⌝ -∗
      d ↦ val_of_loc base -∗ j ↦ iv -∗ code_unit base width i c -∗ Φ v) -∗
    WP unit_expr d j width {{ Φ }}.
  Proof.
    iIntros (Hd Hj Hi) "Hd Hj Hunit Hnext".
    iApply (wp_code_unit_from _ _ _ _ _ _ _ _ _ Hd Hj Hi with "[] Hd Hj Hunit Hnext").
    iApply code_unit_loan.
  Qed.

  Lemma wp_widen_unit d j base width iv i c (Φ : val -> iProp Σ) :
    has_layout_loc d void* -> has_layout_loc j (it_layout i64) -> val_to_Z iv i64 = Some i ->
    d ↦ val_of_loc base -∗ j ↦ iv -∗ code_unit base width i c -∗
    (∀ v, ⌜val_to_Z v u32 = Some c⌝ -∗
      d ↦ val_of_loc base -∗ j ↦ iv -∗ code_unit base width i c -∗ Φ v) -∗
    WP UnOp (CastOp (IntOp u32)) (IntOp (unit_type width)) (unit_expr d j width) {{ Φ }}.
  Proof.
    iIntros (Hd Hj Hi) "Hd Hj Hunit Hnext".
    iApply (wp_widen_unit_from _ _ _ _ _ _ _ _ _ Hd Hj Hi with "[] Hd Hj Hunit Hnext").
    iApply code_unit_loan.
  Qed.
End Unit.
