From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Indexed.
From SnakeEyes.CPython Require Import Fields ReserveCells ASCIIMask UCS4ASCII UCS4Widen
  BytesNewCode BytesNewFrame BytesNewGuard BytesNewCopy BytesNewStatics.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Local Opaque struct_runtime struct__Py_static_objects struct_bytes_singletons
  struct_bytes_character.

Definition bytes_char_index (a : loc) :=
  BinOp AndOp (IntOp i32) (IntOp i32)
    (convert_unit i32 (use{PtrOp} (Val a))%E u8) (i2v 255 i32).

Lemma bytes_index_mask b : Z.land (byte_val b) 255 = byte_val b.
Proof.
  change 255 with (Z.ones 8). rewrite Z.land_ones; last done.
  apply Z.mod_small. apply byte_in_range.
Qed.

Section Character.
  Context `{!refinedcG Σ}.

  Lemma wp_bytes_char_index a p q b (Φ : val -> iProp Σ) :
    pointer_word a p -∗ p ↦{q} [MByte b None] -∗
    (∀ v, ⌜val_to_Z v i32 = Some (byte_val b)⌝ -∗
      pointer_word a p -∗ p ↦{q} [MByte b None] -∗ Φ v) -∗
    WP bytes_char_index a {{ Φ }}.
  Proof.
    rewrite -octet_encoded /bytes_char_index.
    iIntros "Ha Hp Hnext". have Hb := byte_in_range b.
    have Hi : byte_val b ∈ i32 by change (-2147483648 ≤ byte_val b ≤ 2147483647); lia.
    have Hu : byte_val b ∈ u8 by change (0 ≤ byte_val b ≤ 255); lia.
    iPoseProof (read_cursor a p) as "#Hread".
    iApply wp_left_operand.
    iApply (wp_unit_convert i32 _ _ p q u8 _ _ ltac:(by apply has_layout_loc_1) Hu Hi
      with "Hread Ha Hp").
    iIntros "Ha Hp".
    iApply (wp_int_arithop _ _ _ _ (byte_val b) 255 (byte_val b));
      [exact (val_to_of_Z _ _ _ _ (unit_encoded _ _ Hi))|done|
        by rewrite /int_arithop_result bytes_index_mask|done|].
    iIntros (v Hv). iNext. iApply ("Hnext" with "[] Ha Hp").
    iPureIntro. by eapply val_to_of_Z.
  Qed.

  Theorem wp_PyBytes_FromStringAndSize_char e api p q v b :
    val_to_Z v i64 = Some 1 -> fntbl_entry api (bytes_new_body e) -∗
    loc_in_bounds (bn_runtime e) (ly_size struct_runtime) -∗ p ↦{q} [MByte b None] -∗
    WP call_index api p v {{ r,
      ⌜r = val_of_loc (bytes_char (bn_runtime e) b)⌝ ∗ p ↦{q} [MByte b None] }}.
  Proof.
    iIntros (Hv) "Hfn Hrt Hp".
    iAssert (⌜p ≠ NULL_loc⌝ ∗ loc_in_bounds p 0)%I as "[%Hnz #Hbound]".
    { by iApply (bytes_source_allocated _ _ [b] with "Hp"). }
    iApply (wp_bytes_dispatch _ _ _ _ _ _ Hv with "Hfn").
    iSplitR; first by iApply wp_if_precond_alloc.
    iIntros (a k c) "Ha Hk Hc".
    rewrite /bytes_new_branch bool_decide_true; last done.
    bytes_new_jump. wps_bind. iApply wp_operand. iApply wp_left_operand.
    iApply (wp_bytes_char_index with "Ha Hp"). iIntros (u Hu) "Ha Hp".
    iApply (wp_bytes_char _ _ _ _ Hu with "Hrt"). iApply wp_cast_loc; first apply val_to_of_loc.
    iNext. iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
    iIntros (Hc) "Hc". iApply (wps_bytes_return with "Ha Hk [$Hc]"); first done. by iFrame.
  Qed.
End Character.
