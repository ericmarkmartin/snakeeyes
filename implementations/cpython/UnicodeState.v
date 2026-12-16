From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import TruthOps.

Local Open Scope Z_scope.

Definition state_bits (a : loc) (shift mask : Z) :=
  BinOp AndOp (IntOp i32) (IntOp i32)
    (BinOp ShrOp (IntOp i32) (IntOp i32)
      (UnOp (CastOp (IntOp i32)) (IntOp u8)
        (use{IntOp u8} ((UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val a))) at_offset{
          it_layout u8, PtrOp, IntOp i32} (i2v 32 i32)))%E)
      (i2v shift i32)) (i2v mask i32).

Section State.
  Context `{!refinedcG Σ}.

  (* One loan covers all three projected fields. Keep the original
     representation and permission when returning the byte. *)
  Definition state_byte p n :=
    (∃ q v, ⌜val_to_Z v u8 = Some n⌝ ∗ (p +ₗ 32) ↦{q} v)%I.

  (* A reader may open the first byte of a larger mutable structure.
     It must return the identical value and permission fraction, even
     when the caller owns the entire state word. *)
  Definition state_access p n (P : iProp Σ) :=
    (□ (P -∗ ∃ q v, ⌜val_to_Z v u8 = Some n⌝ ∗
      (p +ₗ 32) ↦{q} v ∗ ((p +ₗ 32) ↦{q} v -∗ P)))%I.

  Lemma state_access_byte p n : ⊢ state_access p n (state_byte p n).
  Proof.
    iIntros "!> (%q & %v & %Hv & Hbyte)". iExists q, v. iFrame.
    iSplit; first done. iIntros "Hbyte". iExists q, v. by iFrame.
  Qed.

  Lemma state_byte_agree p n m :
    state_byte p n -∗ state_byte p m -∗ ⌜n = m⌝.
  Proof.
    iIntros "(%q & %v & %Hv & Hv) (%r & %w & %Hw & Hw)".
    have Hlen : length v = length w by rewrite (val_to_Z_length _ _ _ Hv) (val_to_Z_length _ _ _ Hw).
    iDestruct (heap_mapsto_agree _ _ _ _ _ Hlen with "Hv Hw") as %->. iPureIntro. congruence.
  Qed.

  Lemma state_byte_share p n :
    state_byte p n -∗ state_byte p n ∗ state_byte p n.
  Proof.
    iIntros "(%q & %v & %Hv & [Ha Hb])".
    iSplitL "Ha"; iExists (q/2)%Qp, v; by iFrame.
  Qed.

  Lemma wp_state_bits_from a p n shift mask (Φ : val -> iProp Σ) (P : iProp Σ) :
    has_layout_loc a void* -> 0 ≤ shift < 32 ->
    val_to_Z (i2v shift i32) i32 = Some shift ->
    val_to_Z (i2v mask i32) i32 = Some mask ->
    state_access p n P -∗
    a ↦ val_of_loc p -∗ P -∗
    (∀ r, ⌜val_to_Z r i32 = Some (Z.land (n ≫ shift) mask)⌝ -∗
      a ↦ val_of_loc p -∗ P -∗ Φ r) -∗
    WP state_bits a shift mask {{ Φ }}.
  Proof.
    iIntros (Ha Hshift Hx Hy) "#Hloan Ha Hstate Hnext".
    iDestruct ("Hloan" with "Hstate") as (q v Hv) "[Hbyte Hback]".
    have Hrange := val_to_Z_in_range _ _ _ Hv. change (0 ≤ n ≤ 255) in Hrange.
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbyte") as "#Hb".
    rewrite /state_bits. iApply wp_left_operand. iApply wp_left_operand. iApply wp_operand.
    wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    wp_bind. iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    wp_bind. iApply (wp_ptr_offset _ _ p _ _ 32); [apply val_to_of_loc|done| |].
    { by rewrite offset_loc_sz1. }
    iNext. rewrite offset_loc_sz1; last done.
    iApply (wp_deref with "Hbyte"); [by right|apply val_to_of_loc|by apply has_layout_loc_1|
      exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Hbyte". rewrite (mem_cast_id_int _ _ _ Hv).
    iApply (wp_integer_cast _ _ _ _ _ Hv); first by change (-2147483648 ≤ n ≤ 2147483647); lia.
    iIntros (u Hu). iApply (wp_int_arithop _ _ _ _ n shift (n ≫ shift)); [done|done|done| |].
    { split; [done|lia]. }
    iIntros (w Hw). iNext.
    iApply (wp_int_arithop _ _ _ _ (n ≫ shift) mask (Z.land (n ≫ shift) mask));
      [by eapply val_to_of_Z|done|done|done|].
    iIntros (r Hr). iNext. iApply ("Hnext" with "[] Ha [Hbyte Hback]").
    - iPureIntro. by eapply val_to_of_Z.
    - by iApply "Hback".
  Qed.

  Lemma wp_state_bits a p n shift mask (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> 0 ≤ shift < 32 ->
    val_to_Z (i2v shift i32) i32 = Some shift ->
    val_to_Z (i2v mask i32) i32 = Some mask ->
    a ↦ val_of_loc p -∗ state_byte p n -∗
    (∀ r, ⌜val_to_Z r i32 = Some (Z.land (n ≫ shift) mask)⌝ -∗
      a ↦ val_of_loc p -∗ state_byte p n -∗ Φ r) -∗
    WP state_bits a shift mask {{ Φ }}.
  Proof.
    iIntros (Ha Hshift Hx Hy) "Ha Hstate Hnext".
    iApply (wp_state_bits_from _ _ _ _ _ _ _ Ha Hshift Hx Hy
      with "[] Ha Hstate Hnext"). iApply state_access_byte.
  Qed.
End State.
