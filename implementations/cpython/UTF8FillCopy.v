From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch StringBuffers.
From SnakeEyes.CPython Require Import IntegerCell ReserveCells UCS4Widen TruthOps
  MemCopyModel ASCIIMask UTF8ViewASCII UTF8FillFrame UTF8FillAllocate.

Local Open Scope Z_scope.

Definition cache_copy e f :=
  Call (Val (fe_copy e)) [use{PtrOp} (Val (ff_cache f)); use{PtrOp} (Val (ff_start f));
    UnOp (CastOp (IntOp u64)) (IntOp i64) (use{IntOp i64} (Val (ff_len f)))]%E.

Definition cache_terminate f s :=
  (((!{PtrOp} (Val (ff_cache f))) at_offset{it_layout u8, PtrOp, IntOp i64}
      (use{IntOp i64} (Val (ff_len f)))) <-{IntOp u8}
    UnOp (CastOp (IntOp u8)) (IntOp i32) (i2v 0 i32); s)%E.

Section Copy.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition cached_block k bytes :=
    (token MemDomain k (S (length bytes)) ∗ k ↦ terminated bytes)%I.

  Definition copy_cells f k d n :=
    (pointer_word (ff_cache f) k ∗ pointer_word (ff_start f) d ∗
      integer_field (ff_len f) i64 (Z.of_nat n))%I.

  Lemma wps_cache_zero f k n s Q Φ :
    pointer_word (ff_cache f) k -∗ integer_field (ff_len f) i64 n -∗
    (k +ₗ n) ↦|it_layout u8| -∗
    (pointer_word (ff_cache f) k -∗ integer_field (ff_len f) i64 n -∗
      (k +ₗ n) ↦ i2v 0 u8 -∗ WPs s {{ Q, Φ }}) -∗
    WPs cache_terminate f s {{ Q, Φ }}.
  Proof.
    iIntros "Ha Hn Hz Hnext".
    have Heq : (k offset{it_layout u8}ₗ n) = k +ₗ n.
    { change (k +ₗ (1 * n) = k +ₗ n). by rewrite Z.mul_1_l. }
    iAssert (loc_in_bounds (k offset{it_layout u8}ₗ n) 0) as "#Hend".
    { rewrite Heq. iDestruct "Hz" as (old) "(_ & _ & Hold)". by iApply heap_mapsto_loc_in_bounds_0. }
    rewrite /cache_terminate. wps_bind. iApply (wp_cast_int _ _ (i2v 0 u8) 0); [done|done|]. iNext.
    wps_bind. wp_bind. iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    wp_bind. iApply (read_cursor with "Ha"). iIntros "Ha".
    iApply (wp_ptr_offset _ _ _ _ _ n with "Hend"); [apply val_to_of_loc|done|]. iNext.
    rewrite Heq. iApply (wps_store _ _ _ (IntOp u8) with "Hz"); first done.
    iIntros (_) "Hz". by iApply ("Hnext" with "Ha Hn Hz").
  Qed.

  (* memcpy copies the encoded prefix only. The following C byte store
     establishes the NUL even when the copied prefix is empty. *)
  Lemma wps_cache_copy e f k d bytes s Q Φ :
    fntbl_entry (fe_copy e) memcpy_body -∗ copy_cells f k d (length bytes) -∗
    cache_room token (length bytes) k -∗ d ↦ scan_bytes bytes -∗
    (copy_cells f k d (length bytes) -∗ cached_block k bytes -∗ d ↦ scan_bytes bytes -∗
      WPs s {{ Q, Φ }}) -∗
    WPs (expr: (cache_copy e f); cache_terminate f s) {{ Q, Φ }}.
  Proof.
    iIntros "Hcopy (Hk & Hd & Hn) (Htoken & %old & %Hlen & Hdst & Hzero) Hsrc Hnext".
    wps_bind. rewrite /cache_copy. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (read_cursor with "Hk"). iIntros "Hk". iApply (read_cursor with "Hd"). iIntros "Hd".
    iApply wp_operand. iApply (wp_read_integer with "Hn"). iIntros (v Hv) "Hn".
    have Hrange : Z.of_nat (length bytes) ∈ u64.
    { have Hsize := val_to_Z_in_range _ _ _ Hv.
      change (-2^63 ≤ Z.of_nat (length bytes) ≤ 2^63-1) in Hsize.
      change (0 ≤ Z.of_nat (length bytes) ≤ 2^64-1). lia. }
    iApply (wp_integer_cast _ _ _ _ _ Hv Hrange). iIntros (u Hu).
    have Hdata : length old = length (scan_bytes bytes) by rewrite /scan_bytes length_fmap.
    have Hcount : val_to_Z u u64 = Some (Z.of_nat (length (scan_bytes bytes)))
      by rewrite /scan_bytes length_fmap.
    iPoseProof (wp_memcpy_bytes _ _ _ _ _ _ _ Hdata Hcount with "Hcopy Hdst Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(_ & Hdst & Hsrc)".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext.
    iApply (wps_cache_zero with "Hk Hn Hzero"). iIntros "Hk Hn Hzero".
    iApply ("Hnext" with "[$Hk $Hd $Hn] [Htoken Hdst Hzero] Hsrc").
    rewrite /cached_block terminated_scan heap_mapsto_app /scan_bytes length_fmap. by iFrame.
  Qed.
End Copy.
