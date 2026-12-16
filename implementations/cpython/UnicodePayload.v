From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields GCHeader Increment CountWord IntegerCell
  BufferStorage UnicodeState UnicodeClass UnicodeRecord UnicodeExtent UnicodeMemory
  UnicodeData UnicodeJoinProbe UnicodeNewFrame UnicodeAllocator.

Local Open Scope Z_scope.

Section Payload.
  Context `{!refinedcG Σ}.

  (* Data lookup inspects the state twice. The two reads return the
     full permission needed for another mutation or eventual disposal. *)
  Lemma state_access_initialized p c n :
    ⊢ state_access p (class_state c) (initialized_record p c n).
  Proof.
    iIntros "!> (#Hbound & (Hn & Hhash & %Hk & %v & %Hv & Hbyte) & Htail)".
    iExists 1%Qp, v. iSplit; first done. iFrame "Hbyte". iIntros "Hbyte".
    iFrame "Hbound Hn Hhash Htail". iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma read_initialized_data api e p c n :
    data_entries api e (CompactData (class_ascii c)) -∗
    reads_ptr (initialized_record p c n) (call_ptr api p) (new_start p c).
  Proof.
    iIntros "#Hentries !>" (Φ) "Hrecord Hnext".
    iPoseProof (state_access_initialized p c n) as "#Hloan".
    iDestruct "Hrecord" as "(#Hbound & Hstate & Htail)".
    iAssert (data_fields p (class_state c) (CompactData (class_ascii c)))%I as "Hfields".
    { iSplit; first by destruct c. iSplit; first by destruct c.
      by iApply (new_start_bound with "Hbound"). }
    iPoseProof (wp_PyUnicode_DATA_from with "Hloan Hentries [$Hbound $Hstate $Htail] Hfields") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(-> & Hrecord & _)". by iApply "Hnext".
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition unicode_receipt e p c n :=
    (type_word p (nu_type e) ∗ low_count p 1 ∗ upper_half p ∗
      ⌜has_layout_loc p void*⌝ ∗ token ObjectDomain p (record_bytes c n) ∗
      byte_block (p +ₗ 33) 7)%I.

  Definition unicode_record e p c n (bytes : val) :=
    (unicode_receipt e p c n ∗ initialized_record p c n ∗
      ⌜length bytes = payload_bytes c n⌝ ∗ new_start p c ↦ bytes)%I.

  Lemma unicode_owner_contents e p c n :
    new_owner token e p c n ⊣⊢ ∃ bytes, unicode_record e p c n bytes.
  Proof.
    iSplit.
    - iIntros "(Ht & Hcount & Hhi & Hrecord & %Hp & Hticket & Hpad & %bytes & %Hlen & Hbytes)".
      iExists bytes. by iFrame.
    - iIntros "(%bytes & (Ht & Hcount & Hhi & %Hp & Hticket & Hpad) & Hrecord & %Hlen & Hbytes)".
      by iFrame.
  Qed.
End Payload.
