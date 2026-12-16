From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import UnicodeDataCode UnicodeState CharKind TruthOps.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition flag_bit n shift := Z.land (n ≫ shift) 1.

Lemma flag_bit_range n shift : 0 ≤ flag_bit n shift < 2.
Proof.
  unfold flag_bit. change 1 with (Z.ones 1). rewrite Z.land_ones; last done.
  by apply Z.mod_pos_bound.
Qed.

Definition state_code interned kind compact ascii static :=
  interned + 4 * kind + 32 * (bool_to_Z compact + 2 * bool_to_Z ascii + 4 * bool_to_Z static).

Lemma state_fields interned kind compact ascii static :
  0 ≤ interned < 4 -> 0 ≤ kind < 8 ->
  let n := state_code interned kind compact ascii static in
  0 ≤ n ≤ 255 ∧ kind_bits n = kind ∧
  flag_bit n 5 = bool_to_Z compact ∧ flag_bit n 6 = bool_to_Z ascii.
Proof.
  intros Hi Hk. cbv zeta. unfold state_code.
  have Hc : 0 ≤ bool_to_Z compact ≤ 1 by destruct compact; done.
  have Ha : 0 ≤ bool_to_Z ascii ≤ 1 by destruct ascii; done.
  have Hs : 0 ≤ bool_to_Z static ≤ 1 by destruct static; done.
  split; first lia. split; first by apply packed_kind.
  unfold flag_bit. change 1 with (Z.ones 1).
  rewrite !Z.land_ones // !Z.shiftr_div_pow2 //.
  change (2 ^ 1) with 2. change (2 ^ 5) with 32. change (2 ^ 6) with 64.
  split.
  - symmetry. apply Z.mod_unique with (bool_to_Z ascii + 2 * bool_to_Z static); lia.
  - symmetry. apply Z.mod_unique with (bool_to_Z static); lia.
Qed.

Section Flags.
  Context `{!refinedcG Σ}.

  Lemma wp_flag_load_from a p n shift (Φ : val -> iProp Σ) (P : iProp Σ) :
    has_layout_loc a void* -> 0 ≤ shift < 32 ->
    val_to_Z (i2v shift i32) i32 = Some shift ->
    state_access p n P -∗
    a ↦ val_of_loc p -∗ P -∗
    (∀ r, ⌜val_to_Z r u32 = Some (flag_bit n shift)⌝ -∗
      a ↦|void*| -∗ P -∗ Φ r) -∗
    WP UnOp (CastOp (IntOp u32)) (IntOp i32) (state_bits a shift 1) {{ Φ }}.
  Proof.
    iIntros (Ha Hshift Hx) "#Hloan Ha Hstate Hnext". iApply wp_operand.
    iApply (wp_state_bits_from _ _ _ _ 1 _ _ Ha Hshift Hx with "Hloan Ha Hstate"); first done.
    iIntros (v Hv) "Ha Hstate". iApply (wp_integer_cast _ _ _ _ _ Hv).
    { change (0 ≤ flag_bit n shift ≤ 4294967295). have H := flag_bit_range n shift. lia. }
    iIntros (r Hr). iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    by iApply ("Hnext" with "[] Ha Hstate").
  Qed.

  Lemma wp_flag_load a p n shift (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> 0 ≤ shift < 32 ->
    val_to_Z (i2v shift i32) i32 = Some shift ->
    a ↦ val_of_loc p -∗ state_byte p n -∗
    (∀ r, ⌜val_to_Z r u32 = Some (flag_bit n shift)⌝ -∗
      a ↦|void*| -∗ state_byte p n -∗ Φ r) -∗
    WP UnOp (CastOp (IntOp u32)) (IntOp i32) (state_bits a shift 1) {{ Φ }}.
  Proof.
    iIntros (Ha Hshift Hx) "Ha Hstate Hnext".
    iApply (wp_flag_load_from _ _ _ _ _ _ Ha Hshift Hx
      with "[] Ha Hstate Hnext"). iApply state_access_byte.
  Qed.

  Theorem wp_snakeeyes_unicode_compact_from api p n (P : iProp Σ) :
    state_access p n P -∗
    fntbl_entry api impl_snakeeyes_unicode_compact -∗ P -∗
    WP call_ptr api p {{ r, ⌜val_to_Z r u32 = Some (flag_bit n 5)⌝ ∗ P }}.
  Proof.
    iIntros "#Hloan Hfn Hstate". iApply (wp_unary _ _ "op" with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_flag_load_from _ _ _ 5 _ _ Ha with "Hloan Ha Hstate"); [lia|done|].
    iIntros (r Hr) "Ha Hstate". iApply wps_return. by iFrame.
  Qed.

  Theorem wp_snakeeyes_unicode_compact api p n :
    fntbl_entry api impl_snakeeyes_unicode_compact -∗ state_byte p n -∗
    WP call_ptr api p {{ r, ⌜val_to_Z r u32 = Some (flag_bit n 5)⌝ ∗ state_byte p n }}.
  Proof.
    iIntros "Hfn Hstate". iApply (wp_snakeeyes_unicode_compact_from with "[] Hfn Hstate").
    iApply state_access_byte.
  Qed.

  Theorem wp_snakeeyes_unicode_ascii_from api p n (P : iProp Σ) :
    state_access p n P -∗
    fntbl_entry api impl_snakeeyes_unicode_ascii -∗ P -∗
    WP call_ptr api p {{ r, ⌜val_to_Z r u32 = Some (flag_bit n 6)⌝ ∗ P }}.
  Proof.
    iIntros "#Hloan Hfn Hstate". iApply (wp_unary _ _ "op" with "Hfn"). iIntros (a blocks Ha) "Ha".
    rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_flag_load_from _ _ _ 6 _ _ Ha with "Hloan Ha Hstate"); [lia|done|].
    iIntros (r Hr) "Ha Hstate". iApply wps_return. by iFrame.
  Qed.

  Theorem wp_snakeeyes_unicode_ascii api p n :
    fntbl_entry api impl_snakeeyes_unicode_ascii -∗ state_byte p n -∗
    WP call_ptr api p {{ r, ⌜val_to_Z r u32 = Some (flag_bit n 6)⌝ ∗ state_byte p n }}.
  Proof.
    iIntros "Hfn Hstate". iApply (wp_snakeeyes_unicode_ascii_from with "[] Hfn Hstate").
    iApply state_access_byte.
  Qed.
End Flags.
