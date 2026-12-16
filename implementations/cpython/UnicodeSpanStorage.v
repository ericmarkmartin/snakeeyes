From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CPython Require Import MemCopyModel UnicodeClass UnicodeState UnicodeRecord
  UnicodeData UnicodePayload UnicodeAllocator UnicodeJoinProbe UnicodeJoinText
  UnicodeCopyWriter UnicodeCloneEmpty UnicodeSpanCopy.

Local Open Scope Z_scope.

Section Storage.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (xs : text).

  Definition uk_writes copy data links c :=
    (fntbl_entry copy memcpy_body ∗ data_entries data links (CompactData (class_ascii c)))%I.

  (* PyUnicode_New(0, 127) returns the empty singleton. Obtaining
     the data address needs its state byte, even at extent zero. *)
  Lemma uk_copy_empty copy data links p bits R :
    uk_writes copy data links CompactASCII -∗ clone_blank p bits -∗
    (clone_blank p bits -∗ R) -∗ uk_copy copy data p [] R.
  Proof.
    iIntros "[Hcopy Hdata] (%Hflags & #Hp & Hstate) Hnext".
    iPoseProof (uj_data _ _ p bits (CompactData true) with "Hdata") as "#Hread".
    iPoseProof (new_start_bound _ _ with "Hp") as "#Hstart".
    iExists (state_byte p bits ∗ data_fields p bits (CompactData true))%I, (new_start p CompactASCII), [].
    iFrame "Hread Hcopy Hstate". iSplit; first done.
    iSplitR; first by iFrame "Hstart".
    iSplitR; first by rewrite heap_mapsto_nil.
    iIntros "[Hstate _] _". by iApply ("Hnext" with "[$Hp $Hstate]").
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma uk_copy_fresh copy data links new c p xs R :
    uj_fits c xs ->
    uk_writes copy data links c -∗ new_owner token new p c (character_count xs) -∗
    (uj_plain token new p c xs -∗ R) -∗ uk_copy copy data p (uj_units c xs) R.
  Proof.
    iIntros (Hfits) "[Hcopy Hdata] Howner Hnext".
    iDestruct (unicode_owner_contents with "Howner") as (old) "(Hticket & Hrecord & %Hold & Hraw)".
    iPoseProof (read_initialized_data _ _ p _ (character_count xs) with "Hdata") as "#Hread".
    iExists (initialized_record p c (character_count xs)), (new_start p c), old.
    iSplit; first by iPureIntro; rewrite uj_units_size.
    iFrame "Hread Hcopy Hrecord Hraw". iIntros "Hrecord Hbytes".
    iApply ("Hnext" with "[Hticket Hrecord Hbytes]").
    iSplit; first by iPureIntro; split; [apply (uj_valid c)|].
    iFrame "Hticket Hrecord Hbytes". iPureIntro. apply uj_units_size.
  Qed.
End Storage.
