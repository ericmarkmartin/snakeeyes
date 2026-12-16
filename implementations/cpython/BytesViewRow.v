From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Memory Ssize StringBuffers.
From SnakeEyes.CPython Require Import IntegerCell BufferStorage GCHeader InitVar
  Payload ListCells ASCIIMask UTF8ViewASCII BytesNewFrame BytesNewRow BytesViewCode.

Local Open Scope Z_scope.

Section Row.
  Context `{!refinedcG Σ}.

  (* Both the list reader and the variable header writer operate on
     the full ob_size cell. The offset and signed encoding agree. *)
  Lemma size_word_cell p n : size_word p n ⊣⊢ list_size_cell p n.
  Proof.
    iSplit.
    - iIntros "(#Hb & %Hl & %v & %Hv & Hcell)". iFrame "Hb". iExists v. by iFrame.
    - iIntros "[#Hb Hcell]". iDestruct "Hcell" as (v [Hl Hv]) "Hcell".
      iFrame "Hb". iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma wp_Py_SIZE_word api p n :
    fntbl_entry api impl_Py_SIZE -∗ reads_size (size_word p n) (call_ptr api p) n.
  Proof.
    iIntros "#Hfn !>" (Φ) "Hsize Hnext".
    iEval (rewrite size_word_cell) in "Hsize".
    iPoseProof (read_list_size _ p n with "Hfn") as "#Hread".
    iApply ("Hread" with "Hsize"). iIntros (v Hv) "Hsize".
    iEval (rewrite -size_word_cell) in "Hsize". by iApply ("Hnext" with "[] Hsize").
  Qed.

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
