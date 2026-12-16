From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields TruthDispatch UnicodeClass UnicodeState UnicodeUnit
  UnicodeData UnicodeRecord UnicodeMoveFields UTF8ViewFields UnicodeCacheAddress UnicodeWarmFields.
Require SnakeEyes.CPython.UTF8ViewCode.

Local Open Scope Z_scope.

Section Warm.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma uw_state p c n k bytes :
    ⊢ state_access p (class_state c) (uw_record token p c n k bytes).
  Proof.
    iIntros "!> [(Hlen & Hhash & Hstate) Hrest]".
    iDestruct (um_state_access p c with "Hstate") as "(%q & %v & %Hv & Hbyte & Hclose)".
    iExists q, v. iFrame. iSplit; first done. iIntros "Hbyte".
    iDestruct ("Hclose" with "Hbyte") as "Hstate". by iFrame.
  Qed.

  Lemma uw_cache_read api p c n k bytes :
    fntbl_entry api UTF8ViewCode.impl__PyUnicode_UTF8 -∗
    reads_ptr (uw_record token p c n k bytes) (call_ptr api p) k.
  Proof.
    iIntros "#Hfn !>". iIntros (Φ) "(Hflags & Hz & (#Hb & Hlen & Hptr) & Hcache) Hnext".
    iPoseProof (wp__PyUnicode_UTF8 with "Hfn Hb Hptr") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hptr]".
    iApply "Hnext". rewrite /uw_record /view_cache. by iFrame "Hb ∗".
  Qed.

  Lemma uw_data api links p c n k bytes :
    class_ascii c = false ->
    data_entries api links (CompactData (class_ascii c)) -∗
    reads_ptr (uw_record token p c n k bytes) (call_ptr api p) (new_start p c).
  Proof.
    iIntros (Ha) "#Hfn !>". iIntros (Φ) "[(Hlen & Hhash & Hstate) Hrest] Hnext".
    iAssert (loc_in_bounds p (new_extent c)) as "#Hb".
    { rewrite /new_extent Ha. iDestruct "Hrest" as "(_ & [$ _] & _)". }
    iPoseProof (um_data_from_state with "Hb Hfn") as "#Hread".
    iApply ("Hread" with "Hstate"). iIntros "Hstate". iApply "Hnext". by iFrame.
  Qed.

  Lemma uw_valid p c n k bytes :
    class_ascii c = false ->
    ⊢ valid_pointer (uw_record token p c n k bytes) k ∗
      valid_pointer (uw_record token p c n k bytes) (new_start p c).
  Proof.
    iIntros (Ha). iSplit.
    - iIntros "!> (_ & _ & _ & _ & Hbytes)".
      iSplit; first by iApply heap_mapsto_loc_in_bounds_0.
      iApply (heap_mapsto_alive with "Hbytes"). by rewrite cache_extent.
    - iIntros "!> (_ & [_ Hz] & [#Hb _] & _)".
      iSplit; first by iApply new_start_bound; rewrite /new_extent Ha.
      iApply (alloc_alive_loc_mono (new_end p c n)); first done.
      iApply (heap_mapsto_alive with "Hz"). rewrite i2v_length. by apply Nat.pow_nonzero.
  Qed.
End Warm.
