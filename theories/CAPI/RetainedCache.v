From caesium Require Import proofmode.
From iris.bi.lib Require Import fractional.
From SnakeEyes.Runtime Require Import Result Text StringBuffers.
From SnakeEyes.Iris Require Import RetainedBuffer ReuseInput.
From SnakeEyes.CAPI Require Import StringBuffers RadixRoundTrip.

Section Physical.
  Context `{!refinedcG Σ}.

  (* A reserved share may be returned by any number of successive
     readers. Each concurrent reader needs its own share. *)
  Definition cell (k : loc) data : iProp Σ :=
    ∃ (bytes : list byte) q, ⌜k.2 ≠ 0 ∧ byte_val <$> bytes = data ∧ (q < 1)%Qp⌝ ∗
      k ↦{q} terminated bytes.

  Lemma split_cell k data :
    cell k data -∗ cell k data ∗ cell k data.
  Proof.
    iDestruct 1 as (bytes q (Hk & Hbs & Hq)) "Hk".
    have Hsmall : (q / 2 < 1)%Qp.
    { eapply Qp.lt_le_trans with (q:=q); last by apply Qp.le_lteq; left.
      apply Qp.lt_sum. exists (q / 2)%Qp. by rewrite Qp.div_2. }
    iDestruct "Hk" as "[Hl Hr]". iSplitL "Hl"; iExists bytes,(q / 2)%Qp; by iFrame.
  Qed.

  Lemma from_full (k : loc) bytes :
    k.2 ≠ 0 -> k ↦ terminated bytes -∗
    cell k (byte_val <$> bytes) ∗ cell k (byte_val <$> bytes).
  Proof.
    iIntros (Hk) "[Hl Hr]".
    have Hhalf : (1 / 2 < 1)%Qp by apply Qp.lt_sum; exists (1 / 2)%Qp; rewrite Qp.half_half.
    iSplitL "Hl"; iExists bytes,(1 / 2)%Qp; by iFrame.
  Qed.

  Lemma lend_cell k data v (R : iProp Σ) :
    val_to_loc v = Some k -> R -∗ cell k data -∗ read_loan k data v (R ∗ cell k data).
  Proof.
    iIntros (Hv) "HR Hcell".
    iDestruct "Hcell" as (bytes q (Hk & Hbs & Hq)) "Hbytes".
    iSplit; first done. iExists k,bytes,q. iSplit; first done. iFrame "Hbytes".
    iIntros "Hbytes". iFrame "HR". iExists bytes,q. by iFrame.
  Qed.
End Physical.

Section Retained.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable buffers : buffer_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable root : loc -> O -> iProp Σ.
  Variable slot : O -> option (loc * text).

  (* Suitable for a stable immutable cache or inline storage. Objects
     that cannot return a UTF-8 view need no extra fraction. *)
  Definition stable :=
    forall x w k data mid, utf8_view buffers x w (Returned (k,data)) mid ->
      slot x = Some (k,data).

  Definition ready :=
    forall x w s, Text.payload (Codecs.strings (codecs buffers)) w x = Some s ->
    exists k data, slot x = Some (k,data) /\
      location buffers UTF8View w x = Some k /\
      utf8_cache (Codecs.strings (codecs buffers)) w x = Some data.

  Lemma ready_stable : ready -> stable.
  Proof.
    intros Hready x w k data mid Hview. unfold utf8_view in Hview.
    destruct (Text.payload _ w x) as [s|] eqn:Hs; last first.
    { destruct Hview as (e & Hbad & _). discriminate. }
    destruct (Hready x w s Hs) as (ptr & bs & Hslot & Hloc & Hcache).
    rewrite Hcache in Hview.
    destruct Hview as (p & Hp & [= -> ->] & _). congruence.
  Qed.

  Definition reservation x : iProp Σ :=
    match slot x with Some (k,data) => cell k data | None => emp end.
  Definition anchored h x : iProp Σ := root h x ∗ reservation x.

  Lemma duplicate_reservation x :
    reservation x -∗ reservation x ∗ reservation x.
  Proof.
    unfold reservation. destruct (slot x) as [[k data]|]; first by iApply split_cell.
    by iIntros "_".
  Qed.

  Lemma anchored_test :
    owned_test root wp_if_precond -∗ owned_test anchored wp_if_precond.
  Proof.
    iIntros "#H !>" (h x) "[Hroot Hres]". iDestruct ("H" with "Hroot") as "[$ $]". done.
  Qed.

  Lemma anchored_reopen :
    stable ->
    ⊢ reopen runtime anchored (utf8_view buffers) read_loan (λ v k, val_to_loc v = Some k).
  Proof.
    intros Hstable. iIntros "!>" (x w k data mid v h Hv Hk) "[Hroot Hres] $".
    rewrite /anchored /reservation (Hstable x w k data mid Hv).
    by iApply (lend_cell with "Hroot Hres").
  Qed.

  Theorem anchored_trade : stable -> ⊢ retained buffers runtime anchored.
  Proof.
    intros Hstable. iApply retained_by_reopening. by iApply anchored_reopen.
  Qed.
End Retained.
