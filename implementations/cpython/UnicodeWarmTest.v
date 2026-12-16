From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Probe UnicodeClass UnicodeRecord UnicodeData UTF8ViewFlags
  UnicodeMoveFrame UnicodeCacheCheck UnicodeCacheEmpty UnicodeWarmFields UnicodeWarmRead.

Section Cache.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma uw_allocated p c n k bytes :
    uw_record token p c n k bytes -∗ ⌜k ≠ NULL_loc⌝.
  Proof.
    iIntros "(_ & _ & _ & _ & Hbytes)".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hb".
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[x Hx].
    iPureIntro. by intros ->.
  Qed.

  (* The test uses the physical compact data accessor and the
     original cache pointer. Both stay live up to the comparison. *)
  Lemma read_uw_separate e links p c n k bytes :
    class_ascii c = false -> k ≠ NULL_loc -> k.2 ≠ (new_start p c).2 ->
    um_cache_entries e -∗
    data_entries (um_data e) links (CompactData (class_ascii c)) -∗
    reads_flag (uw_record token p c n k bytes) (call_ptr (um_has e) p) true.
  Proof.
    intros Ha Hk Hsep.
    have Hinline : utf8_inline (class_state c) = false by destruct c.
    have Hyes : cache_separate (utf8_inline (class_state c)) k (new_start p c) = true.
    { by rewrite /cache_separate Hinline !bool_decide_eq_true_2. }
    rewrite -Hyes. iIntros "(Hinline & Hfn & #Hcache) #Hdata".
    iApply (read__PyUnicode_HAS_UTF8_MEMORY with "Hfn [Hinline]").
    iSplit.
    - iApply (um_inline_from with "Hinline []"). iApply uw_state.
    - iIntros "!> _". iSplit; first by iApply uw_cache_read.
      iIntros "!> _". iPoseProof (uw_valid token p c n k bytes Ha) as "[$ $]".
      by iApply (uw_data _ _ _ _ _ _ _ _ Ha with "Hdata").
  Qed.
End Cache.
