From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text Memory.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import UnicodeData UnicodeUnit UCS4Header UTF8ViewRead UTF8ViewFrame
  UTF8ViewWarm UTF8FillFrame UTF8FillBuffer UTF8FillRows UTF8FillResult UTF8FillEncode.

Local Open Scope Z_scope.

Section Known.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable e : fill_env.
  Variable h : loc.
  Variable path : unicode_path.
  Variable width : unicode_width.
  Variable n : Z.
  Variable bytes : list byte.
  Variable Err R : iProp Σ.

  (* A non-reentrant encoder can leave the source header and the
     empty cache framed. The output may use either writer storage. *)
  Definition prepared_bytes wr (v : val) :=
    ((⌜val_to_loc v = Some NULL_loc⌝ ∗ writer_cleanup e wr Err) ∨
     (∃ route, ⌜v = val_of_loc (writer_end wr route bytes)⌝ ∗
       writer_payload wr route bytes ∗
       (writer_payload wr route bytes -∗ writer_cleanup e wr R)))%I.

  Definition encode_known :=
    (∀ wr nv, ⌜val_to_Z nv i64 = Some n⌝ -∗ writer_slot wr -∗
      WP encode_to e width wr h (data_pointer h path) nv {{ prepared_bytes wr }})%I.

  Definition cold_delivery k written :=
    ((⌜k = NULL_loc ∧ written = -1⌝ ∗ cache_record h path width n NULL_loc 0 ∗ Err) ∨
      (⌜written = Z.of_nat (length bytes)⌝ ∗ read_loan k (byte_val <$> bytes) (val_of_loc k)
        (published_cache token h path width n k bytes ∗ R)))%I.

  Lemma cold_writer :
    path ≠ CompactData true ->
    ucs_header h path width n -∗ R -∗
    (R -∗ WP Call (Val (fe_nomem e)) [] {{ _, Err }}) -∗
    after_writer token e h bytes (view_ready h cold_delivery).
  Proof.
    iIntros (Hpath) "Hheader HR Hnomem". iSplit.
    - iIntros "Hcache". iApply (wp_wand with "(Hnomem HR)"). iIntros (v) "Herr".
      rewrite /view_ready bool_decide_true; last done. iLeft. iSplit; first done. by iFrame.
    - iIntros (k) "Hcache Hblock".
      iPoseProof (published_cache_loan token h path width n k bytes
        (published_cache token h path width n k bytes ∗ R)%I Hpath
        with "[$Hheader $Hcache $Hblock] [HR]") as "Hkept".
      { iIntros "$". done. }
      iApply (view_kept_ready with "Hkept"). iIntros "Hloan". iRight. iFrame.
      by rewrite /character_count length_fmap.
  Qed.

  Theorem fill_known :
    path ≠ CompactData true -> Z.of_nat (length bytes) < max_int i64 ->
    cache_record h path width n NULL_loc 0 -∗ encode_known -∗
    (R -∗ WP Call (Val (fe_nomem e)) [] {{ _, Err }}) -∗
    fill_encoder token e h (data_pointer h path) width n (view_ready h cold_delivery).
  Proof.
    iIntros (Hpath Hsize) "[Hheader Hcache] Hencode Hnomem". iIntros (wr nv Hnv) "Hwriter".
    iApply (wp_wand with "(Hencode [//] Hwriter)"). iIntros (v) "[Hbad|Hgood]".
    - iLeft. iDestruct "Hbad" as "[$ Hdrop]".
      iApply (wp_wand with "Hdrop"). iIntros (r) "[$ Herr]".
      rewrite /view_ready bool_decide_true; last done. iLeft. iSplit; first done. by iFrame.
    - iDestruct "Hgood" as (route ->) "[Hpayload Hdrop]".
      iApply (encoded_output_ready _ _ _ _ _ _ _ Hsize).
      iFrame "Hcache Hpayload". iIntros "Hpayload". iApply (wp_wand with "(Hdrop Hpayload)").
      iIntros (r) "[$ HR]". by iApply (cold_writer with "Hheader HR Hnomem").
  Qed.
End Known.
