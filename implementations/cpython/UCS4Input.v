From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import UnicodeUnit UCS4Room TruthDispatch.

Local Open Scope Z_scope.

Definition native_units width (s : text) : val :=
  flat_map (λ c, i2v c (unit_type width)) s.

Definition source_at p width (k : nat) := unit_address p width (Z.of_nat k).

Lemma source_at_zero p width : source_at p width 0 = p.
Proof. by rewrite /source_at /unit_address offset_loc_0. Qed.

Lemma source_at_add p width i j :
  source_at (source_at p width i) width j = source_at p width (i + j).
Proof.
  by rewrite /source_at !unit_offset shift_loc_assoc Nat2Z.inj_add Z.mul_add_distr_l.
Qed.

Lemma source_at_alignment p width i :
  has_layout_loc p (it_layout (unit_type width)) ->
  has_layout_loc (source_at p width i) (it_layout (unit_type width)).
Proof.
  rewrite /source_at unit_offset /has_layout_loc /aligned_to
    caesium_config.enforce_alignment_value.
  have H k : (k | p.2) -> (k | p.2 + k * i).
  { intros H. apply Z.divide_add_r; first done. apply Z.divide_factor_l. }
  specialize (H (unit_kind width)). by destruct width.
Qed.

Lemma native_length width s :
  Z.of_nat (length (native_units width s)) = unit_kind width * character_count s.
Proof.
  induction s as [|c s IH].
  - by rewrite /native_units /character_count /= Z.mul_0_r.
  - change (Z.of_nat (length (i2v c (unit_type width) ++ native_units width s)) =
      unit_kind width * Z.of_nat (S (length s))).
    rewrite length_app i2v_length Nat2Z.inj_add IH /character_count Nat2Z.inj_succ.
    have -> : Z.of_nat (ly_size (it_layout (unit_type width))) = unit_kind width by destruct width.
    ring.
Qed.

Section Input.
  Context `{!refinedcG Σ}.

  (* Canonical encodings matter here. The caller's postcondition fixes
     the byte contents of the destination, including provenance bits.
     The terminator is never copied, so its provenance is irrelevant. *)
  Definition ucs_input p width s :=
    (⌜has_layout_loc p (it_layout (unit_type width)) ∧ Forall (λ c, c ∈ unit_type width) s⌝ ∗
      ∃ q zero, ⌜val_to_Z zero (unit_type width) = Some 0⌝ ∗
        p ↦{q} native_units width s ∗ source_at p width (length s) ↦{q} zero)%I.

  Lemma native_append p q width s tail :
    p ↦{q} (native_units width s ++ tail) ⊣⊢
    p ↦{q} native_units width s ∗ source_at p width (length s) ↦{q} tail.
  Proof. by rewrite heap_mapsto_app native_length /source_at unit_offset. Qed.

  Lemma native_split p q width s t :
    p ↦{q} native_units width (s ++ t) ⊣⊢
    p ↦{q} native_units width s ∗ source_at p width (length s) ↦{q} native_units width t.
  Proof. by rewrite /native_units flat_map_app heap_mapsto_app native_length /source_at unit_offset. Qed.

  Lemma source_end_bounds p q width s :
    p ↦{q} native_units width s -∗ loc_in_bounds (source_at p width (length s)) 0.
  Proof.
    iIntros "H". iDestruct (heap_mapsto_loc_in_bounds with "H") as "#Hb".
    iApply (loc_in_bounds_offset with "Hb"); first done.
    all: rewrite /source_at unit_offset -native_length; simpl; unfold addr; lia.
  Qed.

  (* The actual terminator witnesses a live allocation, including when
     the logical input is empty and both cursors point at that word. *)
  Lemma source_terminator_length width zero :
    val_to_Z zero (unit_type width) = Some 0 -> length zero ≠ 0%nat.
  Proof. intros Hzero. rewrite (val_to_Z_length _ _ _ Hzero). by destruct width. Qed.

  Lemma source_end_live p q width zero :
    val_to_Z zero (unit_type width) = Some 0 ->
    ⊢ valid_pointer (p ↦{q} zero) p.
  Proof.
    iIntros (Hzero) "!> H". iDestruct (heap_mapsto_loc_in_bounds_0 with "H") as "#Hb".
    iFrame "Hb". iApply (heap_mapsto_alive with "H"). by eapply source_terminator_length.
  Qed.
End Input.
