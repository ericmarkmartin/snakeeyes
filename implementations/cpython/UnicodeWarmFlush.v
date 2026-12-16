From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeRecord UnicodeData UTF8ViewFields
  UnicodeJoinText UnicodeCacheAddress UnicodeCacheSet UnicodeCacheEmpty UnicodeMoveFrame
  UnicodeMoveCache UnicodeWarmFields UnicodeWarmTest.

Local Open Scope Z_scope.

Section Flush.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R : iProp Σ).

  Definition uw_flush e :=
    (free_api token MemDomain (um_free e) ∗ um_setters e)%I.

  (* Clearing the two cache cells restores the constructor's
     initialized record. The side allocation has been consumed. *)
  Lemma uw_purge e links p c s k bytes R :
    class_ascii c = false -> um_cache_entries e -∗
    data_entries (um_data e) links (CompactData (class_ascii c)) -∗
    uw_flush e -∗ uw_record token p c (character_count s) k bytes -∗
    new_start p c ↦ uj_units c s -∗
    (initialized_record p c (character_count s) -∗ new_start p c ↦ uj_units c s -∗ R) -∗
    um_purge e p R.
  Proof.
    iIntros (Ha) "#Hentries Hdata [Hfree Hset] Hrecord Hpayload Hnext".
    iAssert (⌜k.2 ≠ (new_start p c).2⌝)%I as %Hsep.
    { by iApply (uw_distinct with "Hrecord Hpayload"). }
    iAssert (⌜k ≠ NULL_loc⌝)%I as %Hnz.
    { by iApply (uw_allocated with "Hrecord"). }
    iExists (uw_record token p c (character_count s) k bytes), true.
    iFrame "Hrecord". iSplitL "Hdata".
    { by iApply (read_uw_separate _ _ _ _ _ _ _ _ Ha Hnz Hsep with "Hentries Hdata"). }
    iIntros "(Hflags & Hz & Hview & Hbytes)".
    iPoseProof "Hentries" as "(_ & _ & #Hget)".
    iEval (rewrite cache_ticket) in "Hbytes".
    iApply (um_flush_separate with "Hget Hfree Hset Hbytes Hview").
    iIntros "Hview". iEval (rewrite -view_cache_empty) in "Hview".
    iDestruct "Hview" as "[#Hb Hclear]". iApply ("Hnext" with "[-Hpayload] Hpayload").
    rewrite /initialized_record /initialized_trailer /new_extent Ha. by iFrame "Hb ∗".
  Qed.
End Flush.
