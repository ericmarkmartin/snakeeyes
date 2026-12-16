From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed Binary.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck GCReference ASCIIMask BytesViewGuard
  BytesNewFrame BytesNewRow BytesNewMemory BytesReallocFrame BytesReallocUnique BytesRealloc
  BytesConcatFrame BytesConcatViews BytesAppendSpan BytesAppendTail BytesAppendRecord.
Require SnakeEyes.CPython.ProtocolCode.

Local Open Scope Z_scope.

Section Grow.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (xs ys : list byte) (C Err R : iProp Σ).

  Definition ip_growth api e a get_size n :=
    (⌜ip_links e a⌝ ∗ fntbl_entry api (bc_body e) ∗
      fntbl_entry (bc_is e) (ProtocolCode.impl_Py_IS_TYPE (br_type a)) ∗
      ip_copy_code e ∗ br_services token true a (bc_resize e) get_size ∗
      bytes_bounds token n)%I.

  Definition ip_result a pv flags data C Err R :=
    (type_flags (bn_type (br_new a)) flags ∗ C ∗
      ((pointer_word pv NULL_loc ∗ Err) ∨
       ∃ q, ⌜Z.of_nat (bytes_extent (length data)) ≤ max_int i64⌝ ∗
        pointer_word pv q ∗ bc_result token (br_new a) q data ∗ R))%I.

  (* The resize is the extracted implementation. On allocation failure
     it frees the old block, saves NULL, and raises before releasing the
     right export. On success the result may have a different address. *)
  Theorem wp_PyBytes_Concat_grow api e a get_size pv p q flags xs ys C Err R :
    bytes_flag flags = true -> xs ≠ [] -> ys ≠ [] ->
    Z.of_nat (length xs + length ys) ≤ max_int i64 ->
    ip_growth api e a get_size (length xs + length ys) -∗
    pointer_word pv p -∗ bc_result token (br_new a) p xs -∗
    type_flags (bn_type (br_new a)) flags -∗ ip_input e q ys C -∗
    tracer_disabled (bn_runtime (br_new a)) -∗ br_paths a Err R -∗
    WP call_pair api pv q {{ _, ip_result a pv flags (xs ++ ys) C Err R }}.
  Proof.
    iIntros (Hflags Hxs Hys Hlimit)
      "(%Hlinks & Hapi & His & Hcopy & (#Hentries & #Hcount & Hservices) & Hbounds)
       Hp Hold Hflags Hinput Htrace Hpaths".
    iApply (wp_ip_private token api e a get_size with "[$Hapi $His $Hentries $Hcount] Hp Hold Hflags Hinput"); first done.
    iIntros (view) "Hp [Hrecord Hdata] Hflags Hspan".
    rewrite /ip_operation bool_decide_false; last lia. iIntros (iv Hiv).
    have Hm : (0 < length ys)%nat by destruct ys; [done|simpl; lia].
    have Hlen : length (scan_bytes xs) = length xs by apply length_fmap.
    have Ha : scan_bytes xs ≠ [] by rewrite /scan_bytes; destruct xs; done.
    iEval (rewrite -Hlen) in "Hrecord".
    iPoseProof (br_take_record with "Hrecord Hdata") as "Howned".
    iPoseProof (wp__PyBytes_Resize_unique token true a (bc_resize e) get_size pv iv
      (length xs + length ys) p flags (scan_bytes xs) Err R Hiv Hflags ltac:(lia) Ha ltac:(lia)
      with "[$Hentries $Hcount $Hservices] Hbounds Hp Howned Hflags Htrace Hpaths") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "[Hflags [[-> [Hp Herr]]|Hs]]".
    - iExists (-1). iSplit; first done. rewrite bool_decide_eq_true_2; last lia.
      iPoseProof (br_null_exact with "Hp") as "Hp".
      iApply (ip_null_after_resize with "Hp Hspan"). iIntros "Hp HC".
      iFrame "Hflags HC". iLeft. by iFrame.
    - iDestruct "Hs" as "(%Hresult & %dst & Hp & Hrecord & Hpayload & HR)".
      destruct Hresult as [-> Hbound].
      iExists 0. iSplit; first done. rewrite bool_decide_false; last lia.
      iEval (rewrite take_ge; last lia) in "Hpayload".
      iApply (ip_tail with "Hcopy Hp Hrecord Hpayload Hspan"). iIntros "Hp Hout HC".
      iFrame "Hflags HC". iRight. iExists dst. iFrame.
      by rewrite length_app.
  Qed.
End Grow.
