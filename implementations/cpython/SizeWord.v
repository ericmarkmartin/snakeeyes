From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Ssize.
From SnakeEyes.CPython Require Import InitVar Payload ListCells ListAppendCode.

Section Size.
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
End Size.
