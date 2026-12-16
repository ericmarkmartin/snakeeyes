From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import StringBuffers.
From SnakeEyes.CPython Require Import UnicodeData UnicodeState UnicodeFlags UnicodeUnit
  UnicodeReadHit UCS4Header UTF8ViewFields UTF8ViewRead UTF8ViewFlags UTF8ViewWarm
  UTF8FillCopy.

Local Open Scope Z_scope.

Section Cache.
  Context `{!refinedcG Σ}.

  Definition cache_record h path width n k size :=
    (ucs_header h path width n ∗ view_cache h k size)%I.

  (* Noncompact ASCII and all non-ASCII strings have a cache slot.
     Keep a share of the state byte to recover the source width. *)
  Lemma cache_record_loan h path width n k size :
    path ≠ CompactData true ->
    cache_record h path width n k size -∗ view_meta h k size ∗
      (view_meta h k size -∗ cache_record h path width n k size).
  Proof.
    iIntros (Hpath) "[[Hloc Hlength] Hcache]".
    iDestruct "Hloc" as (state Hkind) "[Hstate Hfields]".
    iAssert (⌜utf8_inline state = false⌝)%I as %Hinline.
    { iDestruct "Hfields" as "[%Hcompact H]".
      destruct path as [[|]|dest].
      - done.
      - iDestruct "H" as "[%Hascii _]". iPureIntro. apply bool_decide_eq_false_2. intros [Ha _]. by rewrite Hascii in Ha.
      - iPureIntro. apply bool_decide_eq_false_2. intros [_ Hc]. by rewrite Hcompact in Hc. }
    iDestruct (state_byte_share with "Hstate") as "[Hstate Hsave]".
    iSplitL "Hstate Hcache".
    { iExists state. rewrite Hinline /view_route. by iFrame. }
    iIntros "(%other & Hother & Hroute)".
    iDestruct (state_byte_agree with "Hsave Hother") as %<-.
    rewrite Hinline /view_route. iFrame "Hlength Hroute". iExists state. by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition published_cache h path width n k bytes :=
    (cache_record h path width n k (Z.of_nat (length bytes)) ∗ cached_block token k bytes)%I.

  Lemma published_cache_loan h path width n k bytes (R : iProp Σ) :
    path ≠ CompactData true ->
    published_cache h path width n k bytes -∗
    (published_cache h path width n k bytes -∗ R) -∗
    view_kept h k (byte_val <$> bytes) R.
  Proof.
    iIntros (Hpath) "[Hrecord [Htoken Hbytes]] Hclose".
    iDestruct (cache_record_loan _ _ _ _ _ _ Hpath with "Hrecord") as "[Hmeta Hrestore]".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hb".
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _].
    change (1 ≤ k.2) in Hlo.
    iExists bytes, 1%Qp. iSplit.
    { iPureIntro. split; first lia. split; first done. by apply Qp.le_lteq; right. }
    rewrite /character_count length_fmap. iFrame "Hmeta Hbytes".
    iIntros "Hmeta Hbytes". iApply "Hclose". iFrame "Htoken Hbytes". by iApply "Hrestore".
  Qed.
End Cache.
