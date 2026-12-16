From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import CString AsciiConversion.

Lemma byte_list_eq (bs cs : list byte) :
  byte_val <$> bs = byte_val <$> cs -> bs = cs.
Proof.
  revert cs. induction bs as [|b bs IH]; intros [|c cs] H; try done.
  rewrite !fmap_cons in H. injection H as He Hrest.
  f_equal; [by apply byte_eq|by apply IH].
Qed.

Section Shares.
  Context `{!refinedcG Σ}.

  Lemma name_shares p q data :
    name (p,q) data -∗ name (p,(q/2)%Qp) data ∗ name (p,(q/2)%Qp) data.
  Proof.
    iIntros "H". iDestruct "H" as (bytes Hbytes) "[H1 H2]".
    iSplitL "H1"; iExists bytes; by iFrame.
  Qed.

  (* A call can hide its byte witnesses existentially. Reconstruct
     their equality from the promised octets, then rejoin the physical
     permissions including the terminating zero. *)
  Lemma join_name p q data :
    name (p,(q/2)%Qp) data -∗ name (p,(q/2)%Qp) data -∗ name (p,q) data.
  Proof.
    iIntros "H1 H2".
    iDestruct "H1" as (bs (Hnz & Hb & Hnul)) "H1".
    iDestruct "H2" as (cs (_ & Hc & _)) "H2".
    have -> : cs = bs by apply byte_list_eq; congruence.
    iExists bs. iSplit; first done. iCombine "H1 H2" as "H". done.
  Qed.

  Lemma split_name p q data :
    name (p,q) data ⊣⊢ name (p,(q/2)%Qp) data ∗ name (p,(q/2)%Qp) data.
  Proof.
    iSplit; first iApply name_shares.
    iIntros "[H1 H2]". by iApply (join_name with "H1 H2").
  Qed.
End Shares.
