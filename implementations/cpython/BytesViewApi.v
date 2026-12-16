From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringBuffers.
From SnakeEyes.Iris Require Import StringBuffers.
From SnakeEyes.CAPI Require Import Unary Ternary Status StringBuffers.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck Payload UnicodeSized
  BytePrefix CStringLength BytesLoan BytesViewFrame BytesViewGuard BytesViewPointer
  BytesViewRequired BytesViewCheck BytesViewValid BytesViewProtocol BytesViewStatus.

Local Open Scope Z_scope.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Theorem wp_bytes_view api e :
    fntbl_entry api (bytes_pointer_body e) -∗ bytes_members e -∗
    bytes_protocol model runtime receiver e AddressOnly -∗
    bytes_api model runtime receiver api.
  Proof.
    iIntros "#Hfn [#Htype #Hfeature] #Hopen !>" (p x w) "Hp Hw".
    iDestruct ("Hopen" with "Hp Hw") as (t flags) "(Hobj & Hflags & Hrest)".
    iPoseProof (wp_Py_TYPE _ p t with "Htype") as "#Hget".
    iApply (wp_PyBytes_AsString with "Hfn Hfeature Hget Hobj Hflags").
    destruct (bytes_flag flags).
    - iDestruct "Hrest" as (bs q (Hbuf & Hloc & Hq)) "(Hbound & _ & Hbytes & Hclose)".
      iFrame "Hbound". iIntros "Hobj Hflags".
      iDestruct ("Hclose" with "Hobj Hflags [//]") as "[$ Hclose]".
      iExists (Returned (p +ₗ 32,byte_val <$> bs)), w. iSplit.
      { iPureIntro. rewrite /bytes_view Hbuf. by eexists. }
      by iApply (lend_bytes _ _ _ _ Hq with "Hbytes Hclose").
    - iDestruct "Hrest" as "[%Hbuf Hfail]". iIntros "Hflags".
      iApply (bytes_named_wand with "(Hfail Hflags)").
      iIntros "(%err & %after & %Herr & $ & Hw)". iExists (Raised err), after. iSplit.
      { iPureIntro. rewrite /bytes_view Hbuf. by exists err. }
      iFrame "Hw". by iPureIntro; apply val_to_of_loc.
  Qed.

  Theorem wp_bytes_status_open api e p s len old saved x w :
    fntbl_entry api (bytes_status_body e) -∗ bytes_members e -∗ bytes_getters e -∗
    (if available saved then emp else strlen_bytes (bv_strlen e)) -∗
    bytes_open model runtime receiver e p x w (bytes_request_of saved) -∗
    pointer_out s (Some old) None -∗ size_out len saved None -∗
    WP call_three api p (val_of_loc s) len
      {{ bytes_size_post model runtime receiver p s len (Some old) saved x w }}.
  Proof.
    iIntros "Hfn [#Htype Hfeature] (Hstart & Hlength & #Hsize) Hstrlen Hopen Hptr Hout".
    iDestruct "Hopen" as (t flags) "(Hobj & Hflags & Hrest)".
    iPoseProof (wp_Py_TYPE _ p t with "Htype") as "#Hget".
    destruct (bytes_flag flags) eqn:Hflag.
    - iDestruct "Hrest" as (bs q (Hbuf & Hloc & Hq)) "(Hbound & HS & Hbytes & Hclose)".
      iDestruct (bytes_address with "Hbytes") as %Hnz.
      have -> : bytes_size_field (bytes_request_of saved) p (Z.of_nat (length bs)) =
        var_size p (Z.of_nat (length bs)) by destruct saved.
      iPoseProof (read_Py_SIZE _ p (Z.of_nat (length bs)) with "Hsize") as "#Hread".
      iApply (wp_PyBytes_AsStringAndSize_known _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hflag Hnz
        with "Hfn Hfeature Hstart Hlength Hget Hread Hstrlen Hobj Hflags Hbound HS Hbytes Hptr Hout").
      iIntros "Hobj Hflags HS Hbytes Hptr Hout".
      iApply (bytes_validated _ _ _ _ _ _ _ _ _ _ _ _ _ Hbuf Hloc Hq
        with "(Hclose Hobj Hflags HS) Hbytes Hptr Hout").
    - iDestruct "Hrest" as "[%Hbuf Hfail]".
      iApply (wp_bytes_checked with "Hfn Hfeature Hget Hobj Hflags Hptr").
      rewrite Hflag. iIntros "Hflags Hptr".
      iApply (bytes_named_wand with "(Hfail Hflags)"). iIntros "Hfail".
      by iApply (bytes_not_written _ _ _ _ _ _ (Some old) with "Hfail Hptr Hout").
  Qed.

  Definition bytes_status_entries api e :=
    (fntbl_entry api (bytes_status_body e) ∗ bytes_members e ∗ bytes_getters e ∗
      strlen_bytes (bv_strlen e))%I.

  Theorem wp_bytes_view_size api e :
    bytes_status_entries api e -∗ bytes_output_error model runtime receiver e -∗
    bytes_protocol model runtime receiver e WithLength -∗
    bytes_protocol model runtime receiver e CheckNUL -∗
    bytes_size_api model runtime receiver api.
  Proof.
    iIntros "(#Hfn & #Hmembers & #Hgetters & #Hstrlen) #Hbad #Hlen #Hnul !>".
    iIntros (p s len old saved x w) "Hp Hptr Hout Hw".
    destruct old as [old|].
    - iApply (wp_bytes_status_open with "Hfn Hmembers Hgetters [] [Hp Hw] Hptr Hout").
      { destruct saved; done. }
      destruct saved; [by iApply ("Hlen" with "Hp Hw")|by iApply ("Hnul" with "Hp Hw")].
    - iDestruct "Hptr" as %[-> _]. iApply (wp_bytes_missing with "Hfn").
      iApply (wp_wand with "(Hbad Hp Hw)"). iIntros (v) "Hfailed".
      iApply (bytes_not_written _ _ _ _ _ _ None with "Hfailed [//] Hout"). done.
  Qed.
End API.
