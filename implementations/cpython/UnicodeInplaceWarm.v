From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import StringBuffers.
From SnakeEyes.CPython Require Import UnicodeState UTF8ViewFields UTF8FillCopy
  UnicodeCacheAddress UnicodeInplaceFields.

Definition uin_warm k bytes :=
  UinSeparate k (Z.of_nat (length bytes)) (terminated bytes).

Section Warm.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The cache produced by the UTF-8 writer can be used directly
     for the separate-cache case. Its own bytes prove separation. *)
  Lemma uin_warm_fields p bits n d raw k bytes :
    length raw ≠ 0%nat ->
    uin_fields token p bits n d raw (uin_warm k bytes) ⊣⊢
      state_byte p bits ∗ view_cache p k (Z.of_nat (length bytes)) ∗
      uin_buffer token d raw ∗ cached_block token k bytes.
  Proof.
    intros Hraw. rewrite /uin_fields /uin_warm /= /uin_side.
    iSplit.
    - iIntros "($ & $ & $ & _ & Hcache)". by rewrite cache_ticket.
    - iIntros "($ & $ & Hdata & Hcache)".
      iAssert (⌜k.2 ≠ d.2⌝)%I as %Hne.
      { iDestruct "Hdata" as "[_ Hdata]".
        by iApply (cache_addresses with "Hcache Hdata"). }
      iFrame "Hdata". iSplit; first by rewrite cache_extent.
      by rewrite cache_ticket.
  Qed.
End Warm.
