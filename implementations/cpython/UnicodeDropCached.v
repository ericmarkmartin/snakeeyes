From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory.
From SnakeEyes.CPython Require Import UnicodeUnit UnicodeClass UnicodeRecord UnicodeState
  UnicodeMoveFrame UnicodeMoveFields UTF8ViewFields UnicodeDropCache.
Require SnakeEyes.CPython.UTF8ViewCode.

Local Open Scope Z_scope.

Section Cache.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The field still contains k after this call. Only the field's
     storage can be reused. The cache bytes and ticket are consumed. *)
  Lemma ud_free_cache e p k size raw (R : iProp Σ) :
    fntbl_entry (um_cache e) UTF8ViewCode.impl__PyUnicode_UTF8 -∗
    free_api token MemDomain (um_free e) -∗ view_cache p k size -∗
    owned_block token MemDomain k raw -∗ (view_cache p k size -∗ R) -∗
    ud_release_cache e p R.
  Proof.
    iIntros "Hget Hfree (#Hb & Hlen & Hptr) Hbytes Hnext".
    iPoseProof (wp__PyUnicode_UTF8 with "Hget Hb Hptr") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[-> Hptr]".
    iPoseProof (wp_free_block with "Hfree Hbytes") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (w) "_".
    by iApply ("Hnext" with "[$Hb $Hlen $Hptr]").
  Qed.

  Definition uw_stale p c n k bytes :=
    (initialized_flags p c n ∗ canonical_zero (new_end p c n) (class_width c) ∗
      view_cache p k (Z.of_nat (length (bytes : list byte))))%I.

  Lemma uw_stale_state p c n k bytes :
    ⊢ state_access p (class_state c) (uw_stale p c n k bytes).
  Proof.
    iIntros "!> [(Hlen & Hhash & Hstate) Hrest]".
    iDestruct (um_state_access p c with "Hstate") as "(%q & %v & %Hv & Hbyte & Hclose)".
    iExists q, v. iFrame. iSplit; first done. iIntros "Hbyte".
    iDestruct ("Hclose" with "Hbyte") as "Hstate". by iFrame.
  Qed.
End Cache.
