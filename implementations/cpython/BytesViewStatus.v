From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Text Codecs StringBuffers.
From SnakeEyes.Iris Require Import Contract StringBuffers.
From SnakeEyes.CAPI Require Import Unary Ternary Status StringBuffers.
From SnakeEyes.CPython Require Import Fields SizeDispatch SequenceCheck Payload UnicodeSized
  BytePrefix CStringLength BytesLoan BytesViewFrame BytesViewGuard BytesViewPointer
  BytesViewRequired BytesViewCheck BytesViewValid BytesViewProtocol.

Local Open Scope Z_scope.

Section API.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition bytes_size_post p s len old saved x w v :=
    (∃ out, ⌜val_to_Z v i32 = Some (encode_result status_code (-1) out).1⌝ ∗
      receiver p x ∗ ∃ written n after,
      ⌜bytes_size model x (available old) (available saved) w out written n after⌝ ∗
      size_out len saved n ∗ data_post read_loan pointer_out s old written
        (runtime after (pending_error out)))%I.

  Lemma bytes_not_written p s len old saved x w :
    (available old = true -> buffer (codecs model) Bytes w x = None) ->
    bytes_failure model runtime receiver (if available old then ExpectedBytes else MissingOutput) p x w -∗
    pointer_out s old None -∗ size_out len saved None -∗
    bytes_size_post p s len old saved x w (i2v (-1) i32).
  Proof.
    iIntros (Hbuf) "(%err & %after & %Herr & Hp & Hw) Hptr Hsize".
    iExists (Raised err). iFrame "Hp". iSplit; first by iPureIntro; eapply val_to_of_Z.
    iExists None, None, after. iFrame "Hsize Hptr Hw". iPureIntro.
    rewrite /bytes_size. destruct (available old); last by repeat split; eexists.
    rewrite Hbuf; first by repeat split; eexists. done.
  Qed.

  Lemma bytes_written p s len old saved x w q bs after out v :
    (q ≤ 1)%Qp ->
    val_to_Z v i32 = Some (encode_result status_code (-1) out).1 ->
    bytes_size model x true (available saved) w out (Some (p +ₗ 32,byte_val <$> bs))
      (bytes_length_out saved (Z.of_nat (length bs))) after ->
    receiver p x -∗ (p +ₗ 32) ↦{q} terminated bs -∗
    ((p +ₗ 32) ↦{q} terminated bs -∗ runtime after (pending_error out)) -∗
    pointer_out s (Some old) (Some (val_of_loc (p +ₗ 32))) -∗
    size_out len saved (bytes_length_out saved (Z.of_nat (length bs))) -∗
    bytes_size_post p s len (Some old) saved x w v.
  Proof.
    iIntros (Hq Hv Hstep) "Hp Hbytes Hclose Hptr Hsize".
    iExists out. iFrame "Hp". iSplit; first done.
    iExists (Some (p +ₗ 32,byte_val <$> bs)), _, after. iFrame "Hsize".
    iSplit; first done. iExists (val_of_loc (p +ₗ 32)). iFrame "Hptr".
    by iApply (lend_bytes _ _ _ _ Hq with "Hbytes Hclose").
  Qed.

  Lemma bytes_validated e p s len old saved x w q bs :
    buffer (codecs model) Bytes w x = Some (byte_val <$> bs) ->
    location model BytesView w x = Some (p +ₗ 32) ->
    (q ≤ 1)%Qp ->
    bytes_finish model runtime receiver e p x w (bytes_request_of saved) bs
      ((p +ₗ 32) ↦{q} terminated bs) -∗
    (p +ₗ 32) ↦{q} terminated bs -∗
    pointer_out s (Some old) (Some (val_of_loc (p +ₗ 32))) -∗
    size_out len saved (bytes_length_out saved (Z.of_nat (length bs))) -∗
    bytes_validate e saved bs (bytes_size_post p s len (Some old) saved x w).
  Proof.
    iIntros (Hbuf Hloc Hq) "Hfinish Hbytes Hptr Hsize".
    destruct saved as [saved|].
    - iDestruct "Hfinish" as "[Hp Hclose]".
      iApply (bytes_written _ _ _ _ _ _ _ _ _ w (Returned tt) _ Hq
        with "Hp Hbytes Hclose Hptr Hsize"); first by eapply val_to_of_Z.
      rewrite /bytes_size Hbuf. exists (p +ₗ 32). by rewrite /= /character_count length_fmap.
    - rewrite /bytes_finish /bytes_request_of /bytes_validate /=. destruct (bytes_nul bs) eqn:Hnul; unfold bytes_nul in Hnul.
      + iApply (wp_wand with "(Hfinish Hbytes)"). iIntros (r) "(%err & %after & %Herr & Hp & Hbytes & Hclose)".
        iApply (bytes_written p s len old None x w q bs after (Raised err) _ Hq
          with "Hp Hbytes Hclose Hptr Hsize"); first by eapply val_to_of_Z.
        rewrite /bytes_size Hbuf. exists (p +ₗ 32). rewrite /= Hnul Hloc. by repeat split; exists err.
      + iDestruct "Hfinish" as "[Hp Hclose]".
        iApply (bytes_written p s len old None x w q bs w (Returned tt) _ Hq
          with "Hp Hbytes Hclose Hptr Hsize"); first by eapply val_to_of_Z.
        rewrite /bytes_size Hbuf. exists (p +ₗ 32). by rewrite /= Hnul.
  Qed.
End API.
