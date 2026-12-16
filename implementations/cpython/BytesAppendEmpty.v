From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck ASCIIMask BytesViewGuard
  BytesNewFrame BytesNewRow BytesReallocFrame BytesReallocDispatch BytesReallocUnpack
  BytesConcatFrame BytesConcatViews BytesAppendSpan BytesAppendTail BytesAppendRecord.

Local Open Scope Z_scope.

Section Empty.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* Even an empty right export reaches resize and memcpy. The old NUL
     supplies a valid destination for the zero-length write. *)
  Theorem wp_PyBytes_Concat_unchanged api e a get_size pv p q flags xs C :
    bytes_flag flags = true ->
    ip_entries api e a get_size -∗ ip_copy_code e -∗
    pointer_word pv p -∗ bc_result token (br_new a) p xs -∗
    type_flags (bn_type (br_new a)) flags -∗ ip_input e q [] C -∗
    WP call_pair api pv q {{ _, pointer_word pv p ∗ bc_result token (br_new a) p xs ∗
      type_flags (bn_type (br_new a)) flags ∗ C }}.
  Proof.
    iIntros (Hflag) "#Hcode Hcopy Hp Hold Hflags Hinput".
    iApply (wp_ip_private with "Hcode Hp Hold Hflags Hinput").
    iIntros (view) "Hp [(Hticket & (Htype & Hlo & Hhi & Hsize) & Hhash & Hend) Hdata] Hflags Hspan".
    iAssert (⌜Z.of_nat (length xs) ≤ max_int i64⌝)%I as %Hlimit.
    { iDestruct "Hsize" as "(_ & _ & %v & %Hv & _)". iPureIntro.
      exact (proj2 (val_to_Z_in_range _ _ _ Hv)). }
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hend") as "#Hendbound".
    rewrite /ip_operation length_nil Nat.add_0_r bool_decide_false; last lia.
    iIntros (iv Hiv). iDestruct "Hcode" as "(_ & _ & _ & _ & Hresize)".
    iPoseProof (wp_br_same_words _ _ _ _ _ _ _ _ _ Hiv Hflag ltac:(lia)
      with "Hresize Hp Htype Hflags Hsize") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Hp & Htype & Hflags & Hsize)".
    iExists 0. iSplit; first done. rewrite bool_decide_false; last lia.
    iApply (ip_tail token e view pv p (br_new a) xs [] C
      with "Hcopy Hp [Hticket Htype Hlo Hhi Hsize Hhash Hend] [Hdata] Hspan").
    - rewrite length_nil Nat.add_0_r /bytes_record /InitVar.written_header. by iFrame.
    - rewrite /br_payload /scan_bytes length_fmap length_nil Nat.add_0_r Nat.sub_diag.
      iFrame "Hdata". iExists []. iSplit; first done. by rewrite heap_mapsto_nil.
    - iIntros "Hp Hout HC". rewrite app_nil_r. by iFrame.
  Qed.
End Empty.
