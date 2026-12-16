From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import ReserveCells ASCIIMask BufferStorage UTF8FillCode MemCopyModel
  ByteArrayConcatFrame BytesNewRow BytesReallocUnpack BytesConcatFrame BytesConcatClear
  BytesConcatViews BytesAppendFrame BytesAppendCopy BytesAppendSpan.

Section Tail.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (xs ys : list byte) (C : iProp Σ) (Φ : val -> iProp Σ).

  Definition ip_copy_code e :=
    (fntbl_entry (bc_start e) impl_PyBytes_AS_STRING ∗
      fntbl_entry (ac_copy (bc_buffers e)) memcpy_body)%I.

  Lemma ip_null_after_resize e view pv ys C Φ :
    pointer_word pv NULL_loc -∗ ip_span e view ys C -∗
    (pointer_word pv NULL_loc -∗ C -∗ Φ VOID) -∗ ip_error e view pv Φ.
  Proof.
    iIntros "Hp Hspan Hnext". iApply (ip_close_span with "Hspan").
    iIntros "HC". iExists NULL_loc. iFrame "Hp".
    rewrite /bc_clear bool_decide_eq_true_2; last done. iIntros "Hp". by iApply ("Hnext" with "Hp HC").
  Qed.

  (* Realloc copied the prefix as raw bytes, including any embedded
     NULs. Only the remaining span is lent to the memcpy call. *)
  Lemma ip_tail e view pv q a xs ys C Φ :
    ip_copy_code e -∗ pointer_word pv q -∗
    bytes_record token a q (length xs + length ys) -∗
    br_payload q (scan_bytes xs) (length xs + length ys) -∗ ip_span e view ys C -∗
    (pointer_word pv q -∗ bc_result token a q (xs ++ ys) -∗ C -∗ Φ VOID) -∗
    ip_fill e view pv (length xs) Φ.
  Proof.
    iIntros "[Hstart Hmem] Hp Hrecord [Hxs Hroom] (%src & Hspan & Hclose) Hnext".
    iAssert (loc_in_bounds q 40) as "#Hb".
    { iDestruct "Hrecord" as "((_ & #Hb & _) & _)". done. }
    iEval (rewrite /scan_bytes length_fmap Nat.add_comm Nat.add_sub) in "Hroom".
    iFrame "Hstart Hmem". iExists q, src, ys. iFrame "Hp Hb Hroom Hspan".
    iIntros "Hp Hys Hspan". iApply ("Hclose" with "Hspan").
    iIntros "HC". iApply ("Hnext" with "Hp [-HC] HC").
    rewrite /bc_result length_app /scan_bytes fmap_app heap_mapsto_app length_fmap. by iFrame.
  Qed.
End Tail.
