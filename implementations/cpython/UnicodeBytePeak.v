From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import ASCIIMask ASCIIPrefix ASCIIMemory UnicodeClass UnicodeUnit
  UCS4Input UCS4ASCII FromWideWord FromWideClass UnicodeUnitsCode UnicodeByteGuard
  UnicodeByteBound UnicodeByteScan UnicodeUnitPeak.

Local Open Scope Z_scope.

Lemma ub_represent s :
  uu_native ByteWidth s -> ∃ bs : list byte, byte_val <$> bs = s.
Proof.
  intros [_ H]. induction H as [|c s Hc Hs [bs <-]].
  - by exists [].
  - change (0 ≤ c ≤ 255) in Hc. have Hb : -1 < c < byte_modulus by change (-1 < c < 256); lia.
    by exists (Byte c Hb :: bs).
Qed.

Lemma ub_peak bs : fw_class (byte_val <$> bs) = ub_class bs.
Proof.
  have Hmax : wide_peak (byte_val <$> bs) ≤ 255.
  { apply uu_peak_le; first done. rewrite Forall_fmap. apply Forall_forall.
    intros b _. change (byte_val b ≤ 255). have := byte_in_range b. lia. }
  have Hiff : wide_peak (byte_val <$> bs) < 128 ↔ ub_ascii bs.
  { transitivity (wide_peak (byte_val <$> bs) ≤ 127); first lia.
    rewrite uu_peak_le; last done. rewrite Forall_fmap /ub_ascii.
    change (Forall (λ b, byte_val b ≤ 127) bs ↔ Forall (λ b, byte_val b < 128) bs).
    rewrite !Forall_forall. split; intros H b Hin; specialize (H b Hin); lia. }
  rewrite /fw_class /storage_for /ub_class.
  destruct (decide (wide_peak (byte_val <$> bs) < 128)).
  - rewrite decide_True; [done|tauto].
  - rewrite decide_True; last lia. rewrite decide_False; [done|tauto].
Qed.

Section Read.
  Context `{!refinedcG Σ}.

  (* Inputs with a sufficient in-span bound always go through the
     extracted scanner. For the others, a bound in the containing
     allocation suffices. An explicit fallback is available only if
     the original span alone cannot discharge the guard. *)
  Definition ub_checked api p q bs :=
    if decide (ub_room p bs (length bs)) then fntbl_entry api impl_ucs1lib_find_max_char
    else ((fntbl_entry api impl_ucs1lib_find_max_char ∗ ub_ready p bs) ∨
      (p ↦{q} scan_bytes bs -∗ uu_scan api p q ByteWidth (byte_val <$> bs)))%I.

  Lemma ub_checked_bound api p q bs n :
    ub_room p bs n ->
    fntbl_entry api impl_ucs1lib_find_max_char -∗ loc_in_bounds p n -∗ ub_checked api p q bs.
  Proof.
    iIntros (Hroom) "Hfn Hb". rewrite /ub_checked. case_decide; first done.
    iLeft. iFrame. by iApply (ub_ready_bound _ _ _ Hroom with "Hb").
  Qed.

  Lemma ub_checked_call api p q bs :
    bs ≠ [] -> ub_checked api p q bs -∗ p ↦{q} scan_bytes bs -∗
    uu_scan api p q ByteWidth (byte_val <$> bs).
  Proof.
    iIntros (Hne) "Hchecked Hbytes". iEval (rewrite /ub_checked) in "Hchecked".
    iAssert (fntbl_entry api impl_ucs1lib_find_max_char ∗ ub_ready p bs ∗ p ↦{q} scan_bytes bs ∨
      uu_scan api p q ByteWidth (byte_val <$> bs))%I with "[Hchecked Hbytes]" as "[Hrun|$]".
    { case_decide as Hroom.
      - iLeft. iFrame "Hchecked".
        iPoseProof (scan_view_bytes_at q p bs Hne) as "#Hview".
        iDestruct (ub_ready_local _ _ _ _ Hroom with "Hview Hbytes") as "#Hready".
        by iFrame "Hready Hbytes".
      - iDestruct "Hchecked" as "[[Hfn Hready]|Hother]"; first by iLeft; iFrame.
        iRight. by iApply "Hother". }
    iDestruct "Hrun" as "(Hfn & Hready & Hbytes)".
    rewrite /uu_scan length_fmap /source_at unit_offset ub_peak -scan_encoding.
    change (unit_kind ByteWidth) with 1. rewrite Z.mul_1_l.
    by iApply (wp_ucs1_readonly _ _ _ _ Hne with "Hfn Hready Hbytes").
  Qed.

  Theorem wp_uu_byte_scan api p q s :
    uu_native ByteWidth s -> s ≠ [] ->
    (∀ bs, ⌜byte_val <$> bs = s⌝ -∗ ub_checked api p q bs) -∗
    p ↦{q} native_units ByteWidth s -∗ uu_scan api p q ByteWidth s.
  Proof.
    intros Hvalid Hne. destruct (ub_represent _ Hvalid) as [bs <-].
    rewrite -scan_encoding. iIntros "Hcheck Hbytes".
    iApply (ub_checked_call with "(Hcheck []) Hbytes"); [by intros ->|done].
  Qed.
End Read.
