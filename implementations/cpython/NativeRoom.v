From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import BufferStorage UnicodeUnit UCS4Input UCS4Span.

Local Open Scope Z_scope.

Section Room.
  Context `{!refinedcG Σ}.

  Definition native_room p width (n : nat) :=
    (⌜has_layout_loc p (it_layout (unit_type width))⌝ ∗
      byte_block p (ly_size (it_layout (unit_type width)) * n))%I.

  Lemma native_room_empty p width :
    native_room p width 0 -∗ p ↦ native_units width [].
  Proof.
    iIntros "(_ & %v & %Hv & Hv)". rewrite Nat.mul_0_r in Hv.
    apply nil_length_inv in Hv. by subst v.
  Qed.

  Lemma native_room_one p width :
    native_room p width 1 ⊣⊢ p ↦|it_layout (unit_type width)|.
  Proof. by rewrite /native_room Nat.mul_1_r block_layout. Qed.

  Lemma native_rooms p width m n :
    native_room p width (m + n) ⊣⊢
    native_room p width m ∗ native_room (source_at p width m) width n.
  Proof.
    rewrite /native_room Nat.mul_add_distr_l.
    set a := (ly_size (it_layout (unit_type width)) * m)%nat.
    set b := (ly_size (it_layout (unit_type width)) * n)%nat.
    rewrite (split_block p (a + b) a ltac:(lia)).
    have -> : (a + b - a = b)%nat by lia.
    have -> : p +ₗ Z.of_nat a = source_at p width m.
    { by rewrite /a Nat2Z.inj_mul unit_scale /source_at unit_offset. }
    iSplit.
    - iIntros "(%Hp & Hm & Hn)". iFrame. iPureIntro. split; first done.
      by apply source_at_alignment.
    - by iIntros "((%Hp & $) & _ & $)".
  Qed.

  Lemma native_room_bound p width n :
    native_room p width n -∗ loc_in_bounds (source_at p width n) 0.
  Proof.
    iIntros "(_ & %v & %Hv & Hv)".
    iDestruct (heap_mapsto_loc_in_bounds with "Hv") as "#Hb".
    iApply (loc_in_bounds_offset with "Hb"); first done.
    all: rewrite /source_at unit_offset; simpl; unfold addr.
    - have := unit_positive width. nia.
    - rewrite Hv Nat2Z.inj_mul unit_scale. lia.
  Qed.
End Room.
