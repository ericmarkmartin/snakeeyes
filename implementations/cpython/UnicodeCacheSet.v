From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Binary Indexed Memory.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell UTF8ViewFields
  UnicodeResizeEntry UnicodeMoveFrame UnicodeMoveCache.
Require SnakeEyes.CPython.UTF8ViewCode.

Local Open Scope Z_scope.

Section Cache.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Definition um_setters e :=
    (fntbl_entry (um_set_length e) UTF8ViewCode.impl_PyUnicode_SET_UTF8_LENGTH ∗
     fntbl_entry (um_set e) UTF8ViewCode.impl_PyUnicode_SET_UTF8)%I.

  (* Both paths write the byte count before the cache pointer.
     Neither path dereferences the old, possibly stale pointer. *)
  Lemma um_set_cache e p k old q n R :
    um_setters e -∗ view_cache p k old -∗ (view_cache p q n -∗ R) -∗
    ur_call (um_set_length e) p n (λ _, WP call_pair (um_set e) p q {{ _, R }}).
  Proof.
    iIntros "[Hlength Hset] (#Hb & Hlen & Hptr) Hnext". iIntros (v Hv).
    iDestruct (forget_integer with "Hlen") as "Hlen".
    iDestruct (forget_word with "Hptr") as "Hptr".
    iPoseProof (wp_PyUnicode_SET_UTF8_LENGTH _ _ _ _ Hv with "Hlength Hb Hlen") as "Hwrite".
    iApply (wp_wand with "Hwrite"). iIntros (r) "[_ Hlen]".
    iPoseProof (wp_PyUnicode_SET_UTF8 with "Hset Hb Hptr") as "Hwrite".
    iApply (wp_wand with "Hwrite"). iIntros (w) "[_ Hptr]".
    by iApply ("Hnext" with "[$Hb $Hlen $Hptr]").
  Qed.

  Lemma um_flush_separate token e p k old data R :
    fntbl_entry (um_cache e) UTF8ViewCode.impl__PyUnicode_UTF8 -∗
    free_api token MemDomain (um_free e) -∗ um_setters e -∗
    owned_block token MemDomain k data -∗ view_cache p k old -∗
    (view_cache p NULL_loc 0 -∗ R) -∗ um_flush e p R.
  Proof.
    iIntros "Hget Hfree Hset Hdata (#Hb & Hlen & Hptr) Hnext".
    iPoseProof (wp__PyUnicode_UTF8 with "Hget Hb Hptr") as "Hread".
    iApply (wp_wand with "Hread"). iIntros (v) "[-> Hptr]".
    iPoseProof (wp_free_block _ _ _ _ _ with "Hfree Hdata") as "Hdrop".
    iApply (wp_wand with "Hdrop"). iIntros (r) "_".
    iPoseProof (um_set_cache _ _ k old _ _ _ with "Hset [$Hb $Hlen $Hptr] Hnext") as "Hreset".
    by iApply "Hreset".
  Qed.
End Cache.
