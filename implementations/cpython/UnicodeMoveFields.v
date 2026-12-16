From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Fields IntegerCell UnicodeState UnicodeFlags UnicodeClass
  UnicodeUnit UnicodeData UnicodeRecord UnicodeExtent UnicodeJoinProbe UnicodePayload UnicodeMoveFrame
  UnicodeMoveMeasure UnicodeMoveRestore.
Require SnakeEyes.CPython.UnicodeCharCode SnakeEyes.CPython.UnicodeWriteCode
  SnakeEyes.CPython.UnicodeDataCode.

Local Open Scope Z_scope.

Section Record.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ).

  Definition um_state p c := integer_field (p +ₗ 32) u8 (class_state c).

  Definition um_store_entries e links c :=
    (fntbl_entry (um_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind ∗
      data_entries (um_data e) links (CompactData (class_ascii c)) ∗
      fntbl_entry (um_write e) UnicodeWriteCode.impl_PyUnicode_WRITE)%I.

  Definition um_pending p c n :=
    (loc_in_bounds p (new_extent c) ∗
      (p +ₗ 16) ↦|it_layout i64| ∗ integer_field (p +ₗ 24) i64 (-1) ∗
      um_state p c ∗ new_end p c n ↦|it_layout (unit_type (class_width c))| ∗
      if class_ascii c then emp else clear_cache p)%I.

  Lemma um_state_access p c :
    ⊢ state_access p (class_state c) (um_state p c).
  Proof.
    iIntros "!> (%Ha & %v & %Hv & Hstate)".
    iExists 1%Qp, v. iFrame "Hstate". iSplit; first done.
    iIntros "Hstate". iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma um_observe_record e p c n :
    fntbl_entry (um_kind e) UnicodeCharCode.impl_snakeeyes_unicode_kind -∗
    fntbl_entry (um_ascii e) UnicodeDataCode.impl_snakeeyes_unicode_ascii -∗
    um_observe e p c (initialized_record p c n).
  Proof.
    iIntros "#Hkind #Hascii".
    iPoseProof (state_access_initialized p c n) as "#Hstate".
    iSplit.
    - iApply (uj_width_from with "Hstate Hkind"). by destruct c.
    - iIntros "!>" (Φ) "HP Hnext".
      iPoseProof (wp_snakeeyes_unicode_ascii_from with "Hstate Hascii HP") as "Hflag".
      iApply (wp_wand with "Hflag"). iIntros (v) "[%Hv HP]".
      iApply ("Hnext" with "[] HP"). by destruct c.
  Qed.

  (* After a successful realloc, only the already initialized
     kind byte and the new bounds are needed to locate the data. *)
  Lemma um_data_from_state api links p c :
    loc_in_bounds p (new_extent c) -∗
    data_entries api links (CompactData (class_ascii c)) -∗
    reads_ptr (um_state p c) (call_ptr api p) (new_start p c).
  Proof.
    iIntros "#Hb #Hentries !>" (Φ) "Hstate Hnext".
    iPoseProof (um_state_access p c) as "#Hloan".
    iAssert (data_fields p (class_state c) (CompactData (class_ascii c)))%I as "Hfields".
    { iSplit; first by destruct c. iSplit; first by destruct c.
      by iApply (new_start_bound with "Hb"). }
    iPoseProof (wp_PyUnicode_DATA_from with "Hloan Hentries Hstate Hfields") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "(-> & Hstate & _)". by iApply "Hnext".
  Qed.

  Lemma um_store_record e links p c n R :
    um_store_entries e links c -∗ um_pending p c n -∗
    (initialized_record p c n -∗ R) -∗ um_record e p c n R.
  Proof.
    iIntros "(#Hkind & #Hdata & Hwrite) (#Hb & Hl & Hhash & Hstate & Hz & Htail) Hnext".
    iAssert (loc_in_bounds p 40) as "#H40".
    { iApply (loc_in_bounds_shorten with "Hb").
      have H := new_extent_bytes c. rewrite (proj1 (class_footprint c)) in H.
      destruct (class_ascii c); lia. }
    iExists (um_state p c). iFrame "Hstate Hwrite H40 Hl Hz".
    iSplitR.
    { iApply (uj_width_from _ p (class_state c) with "[] Hkind");
        [by destruct c|iApply um_state_access]. }
    iSplitR; first by iApply (um_data_from_state with "Hb Hdata").
    iIntros "Hstate Hlen Hzero".
    by iApply ("Hnext" with "[$Hb $Hlen $Hhash $Hstate $Hzero $Htail]").
  Qed.
End Record.
