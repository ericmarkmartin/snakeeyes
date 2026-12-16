From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text StringBuffers.
From SnakeEyes.CAPI Require Import Unary Ternary StringBuffers.
From SnakeEyes.CPython Require Import SequenceCheck GCHeader InitVar ObjectDropType
  BytesNewFrame BytesNewRow BytesLoan BytePrefix CStringLength BytesViewFrame BytesViewGuard
  BytesViewPointer BytesViewValid BytesViewRow.

Local Open Scope Z_scope.

Section Loaded.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Theorem wp_bytes_loaded d e api p flags bs :
    bytes_flag flags = true ->
    fntbl_entry api (bytes_pointer_body e) -∗ bytes_members e -∗
    type_flags (bn_type d) flags -∗ bytes_loaded token d p bs -∗
    WP call_ptr api p {{ v, type_flags (bn_type d) flags ∗
      read_loan (p +ₗ 32) (byte_val <$> bs) v (bytes_loaded token d p bs) }}.
  Proof.
    iIntros (Hflag) "Hfn [#Htype Hfeature] Hflags (Hticket & (Hobj & Hcount) & Hhash & Hbytes)".
    iDestruct "Hticket" as "(%Ha & #Hb & Htoken)".
    iPoseProof (wp_Py_TYPE_word _ p (bn_type d) with "Htype") as "#Hget".
    iApply (wp_PyBytes_AsString with "Hfn Hfeature Hget Hobj Hflags").
    rewrite Hflag. iFrame "Hb". iIntros "Hobj $".
    iApply (lend_bytes with "Hbytes"); first done. iIntros "Hbytes". by iFrame.
  Qed.

  Theorem wp_bytes_loaded_status d e api p flags bs s len old saved (Φ : val -> iProp Σ) :
    bytes_flag flags = true ->
    fntbl_entry api (bytes_status_body e) -∗ bytes_members e -∗ bytes_getters e -∗
    (if available saved then emp else strlen_bytes (bv_strlen e)) -∗
    type_flags (bn_type d) flags -∗ bytes_loaded token d p bs -∗
    pointer_out s (Some old) None -∗ size_out len saved None -∗
    (type_flags (bn_type d) flags -∗
      pointer_out s (Some old) (Some (val_of_loc (p +ₗ 32))) -∗
      size_out len saved (bytes_length_out saved (Z.of_nat (length bs))) -∗
      read_loan (p +ₗ 32) (byte_val <$> bs) (val_of_loc (p +ₗ 32)) (bytes_loaded token d p bs) -∗
      bytes_validate e saved bs Φ) -∗
    WP call_three api p (val_of_loc s) len {{ Φ }}.
  Proof.
    iIntros (Hflag) "Hfn [#Htype Hfeature] (Hstart & Hlength & #Hsize) Hstrlen Hflags
      (Hticket & (Hobj & Hlo & Hhi & HS) & Hhash & Hbytes) Hptr Hout Hnext".
    iDestruct "Hticket" as "(%Ha & #Hb & Htoken)".
    iPoseProof (wp_Py_TYPE_word _ p (bn_type d) with "Htype") as "#Hget".
    iPoseProof (wp_Py_SIZE_word _ p (Z.of_nat (length bs)) with "Hsize") as "#Hread".
    iDestruct (bytes_address with "Hbytes") as %Hnz.
    iApply (wp_PyBytes_AsStringAndSize_known _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hflag Hnz
      with "Hfn Hfeature Hstart Hlength Hget Hread Hstrlen Hobj Hflags Hb HS Hbytes Hptr Hout").
    iIntros "Hobj Hflags HS Hbytes Hptr Hout".
    iApply ("Hnext" with "Hflags Hptr Hout").
    iApply (lend_bytes with "Hbytes"); first done. iIntros "Hbytes".
    rewrite /bytes_loaded /bytes_ticket /written_header. iFrame "Hb". by iFrame.
  Qed.
End Loaded.
