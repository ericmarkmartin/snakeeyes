From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory Ssize StringBuffers.
From SnakeEyes.CPython Require Import IntegerCell BufferStorage GCHeader InitVar
  ASCIIMask UTF8ViewASCII BytesNewFrame BytesNewRow BytesViewCode.
From SnakeEyes.CPython Require Export SizeWord.

Local Open Scope Z_scope.

Section Row.
  Context `{!refinedcG Σ}.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition bytes_loaded d p bs :=
    (bytes_ticket token p (length bs) ∗
      written_header p (bn_type d) (Some (Z.of_nat (length bs))) ∗
      integer_field (p +ₗ 24) i64 (-1) ∗ (p +ₗ 32) ↦ terminated bs)%I.

  Lemma bytes_load_record d p bs :
    bytes_record token d p (length bs) ∗ (p +ₗ 32) ↦ scan_bytes bs ⊣⊢ bytes_loaded d p bs.
  Proof.
    have Hz : [zero_byte] = i2v 0 u8 := terminated_scan [].
    rewrite /bytes_record /bytes_loaded /bytes_end terminated_scan heap_mapsto_app Hz.
    rewrite /scan_bytes length_fmap. iSplit.
    - iIntros "[(Ha & Hb & Hc & Hd) He]". by iFrame.
    - iIntros "(Ha & Hb & Hc & Hd & He)". by iFrame.
  Qed.

  Lemma bytes_forget_loaded d p bs :
    bytes_loaded d p bs -∗ bytes_private token d p (length bs).
  Proof.
    rewrite -bytes_load_record. iIntros "[$ Hdata]".
    iExists (scan_bytes bs). iFrame "Hdata". iPureIntro. by rewrite /scan_bytes length_fmap.
  Qed.
End Row.
