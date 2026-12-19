From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import ASCIIMask MemCompare UnicodeUnit UCS4Input UCS4ASCII
  UnicodeNativeBytes WideCharStorage UnicodeComparePlan UnicodeCompareInline.

Local Open Scope Z_scope.

(* On the pinned ABI the four-byte case is wmemcmp over signed
   32-bit units. Python code points all have nonnegative encodings. *)
Definition uo_library e (wide : bool) := if wide then uo_wide e else uo_bytes e.
Definition uo_width (wide : bool) := if wide then LongWidth else ByteWidth.

Lemma uo_octets s :
  Forall (λ c, c ∈ u8) s -> ∃ xs, s = byte_val <$> xs ∧ native_units ByteWidth s = scan_bytes xs.
Proof.
  intros Hs. have [xs Hxs] := native_serialized ByteWidth s Hs.
  exists xs. split; last done.
  apply (native_injective ByteWidth); first done.
  - apply Forall_fmap. apply Forall_forall. intros b _.
    have H := byte_in_range b. change (0 ≤ byte_val b ≤ 255). lia.
  - have Hn := native_length ByteWidth s.
    rewrite Hxs /scan_bytes length_fmap /character_count /unit_kind in Hn. rewrite length_fmap. lia.
  - by rewrite Hxs scan_encoding.
Qed.

Section Words.
  Context `{!refinedcG Σ}.

  Definition wide_compare api :=
    (□ ∀ d r n α β s t, ⌜length s = length t⌝ -∗
      ⌜valid_text s⌝ -∗ ⌜valid_text t⌝ -∗
      ⌜has_layout_loc d (it_layout i32)⌝ -∗ ⌜has_layout_loc r (it_layout i32)⌝ -∗
      ⌜val_to_Z n u64 = Some (character_count s)⌝ -∗
      d ↦{α} units Wide s -∗ r ↦{β} units Wide t -∗
      WP mem_compare_call api d r n {{ v, d ↦{α} units Wide s ∗ r ↦{β} units Wide t ∗
        ∃ z, ⌜val_to_Z v i32 = Some z ∧ Z.sgn z = compare_text s t⌝ }})%I.

  Definition uo_service e (wide : bool) :=
    if wide then wide_compare (uo_wide e) else mem_compare (uo_bytes e).

  (* The 16-bit case has no such reduction to byte order. It runs
     the same scalar loop as a pair with differing widths. *)
  Lemma wp_uo_compare e wide d r α β s t n :
    length s = length t ->
    uo_native d (uo_width wide) s -> uo_native r (uo_width wide) t ->
    val_to_Z n u64 = Some (character_count s) ->
    uo_service e wide -∗
    d ↦{α} native_units (uo_width wide) s -∗ r ↦{β} native_units (uo_width wide) t -∗
    WP mem_compare_call (uo_library e wide) d r n {{ v,
      d ↦{α} native_units (uo_width wide) s ∗ r ↦{β} native_units (uo_width wide) t ∗
      ∃ z, ⌜val_to_Z v i32 = Some z ∧ Z.sgn z = compare_text s t⌝ }}.
  Proof.
    iIntros (Hlen [Hd [Hs Hx]] [Hr [Ht Hy]] Hn) "Hlib Hs Ht". destruct wide.
    - iPoseProof ("Hlib" $! d r n α β s t with "[] [] [] [] [] [] [Hs] [Ht]") as "Hrun";
        try done.
      + by rewrite wchar_bytes.
      + by rewrite wchar_bytes.
      + iApply (wp_wand with "Hrun"). iIntros (v) "(Hs & Ht & $)".
        iEval (rewrite wchar_bytes //) in "Hs". iEval (rewrite wchar_bytes //) in "Ht".
        by iSplitL "Hs".
    - have [xs [Hs' Hxs]] := uo_octets s Hx. have [ys [Ht' Hys]] := uo_octets t Hy.
      have Hbytes : length xs = length ys by rewrite Hs' Ht' !length_fmap in Hlen.
      have Hcount : val_to_Z n u64 = Some (Z.of_nat (length xs)).
      { by rewrite Hn /character_count Hs' length_fmap. }
      iEval (rewrite Hxs) in "Hs". iEval (rewrite Hys) in "Ht".
      iApply (wp_wand with "(Hlib [] [] Hs Ht)"); [done|done|].
      iIntros (v) "(Hs & Ht & Hresult)".
      rewrite /uo_width Hxs Hys Hs' Ht'. by iFrame.
  Qed.
End Words.
