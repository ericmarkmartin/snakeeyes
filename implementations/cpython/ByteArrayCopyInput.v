From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ASCIIMask GCTrackFrame NoMemoryGuard ReserveState
  ReserveHeap InitReserve BytesNewCopy ByteArrayNewFrame ByteArrayNewCopy ByteArrayNewRow
  ByteArrayNew ByteArrayNewHeader ByteArrayNewReserve ByteArrayCopyLoan ByteArrayCopyDispatch.
From SnakeEyes.Examples.StringBuffers Require Import ArrayFrame.

Local Open Scope Z_scope.

Definition initialized_copy (data : option (list byte)) bs :=
  data = Some bs ∨ (data = None ∧ bs = []).

Section Input.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (q : Qp) (bs : list byte).

  (* NULL may be used when constructing an empty copy. A positive
     length requires a read permission on the entire input. *)
  Definition array_input src q bs :=
    (⌜src = NULL_loc ∧ bs = []⌝ ∨ src ↦{q} scan_bytes bs)%I.

  Lemma choose_array_input src q bs :
    array_input src q bs -∗ ∃ data, ⌜initialized_copy data bs⌝ ∗
      bytes_argument src q (length bs) data.
  Proof.
    iIntros "[%H|Hsrc]".
    - destruct H as [-> ->]. iExists None. by iPureIntro; split; [right|done].
    - iExists (Some bs). iFrame. by iPureIntro; split; [left|done].
  Qed.

  Lemma restore_array_input src q bs data :
    initialized_copy data bs ->
    bytes_argument src q (length bs) data -∗ array_input src q bs.
  Proof.
    iIntros ([->|[-> ->]]) "Hsrc".
    - iRight. by iDestruct "Hsrc" as "[_ $]".
    - iDestruct "Hsrc" as %->. by iLeft.
  Qed.

  Lemma as_copied_array p bs data :
    initialized_copy data bs ->
    array_row token p (length bs) data -∗ copied_array token p bs.
  Proof.
    intros [->|[-> ->]]; first by iIntros "$".
    rewrite /copied_array /array_row /array_buffer /=. by iIntros "$".
  Qed.

  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).

  Definition array_restored e r src q bs (P : iProp Σ) :=
    (array_inventory e r ∗ array_input src q bs ∗ P)%I.

  Definition array_copied e r src q bs w p :=
    (array_restored e r src q bs (heap w None) ∗
      array_owned token e p ∗ copied_array token p bs)%I.

  Theorem wp_array_input e api r d src q v bs w :
    val_to_Z v i64 = Some (Z.of_nat (length bs)) -> array_rt e = reserve_runtime pool ->
    array_calls token e api r d -∗ recovery_entries env c pool (an_oom e) -∗
    array_inventory e r -∗ heap w None -∗ array_input src q bs -∗
    WP call_index api src v {{ array_created (array_restored e r src q bs (recovery w))
      (array_copied e r src q bs w) }}.
  Proof.
    iIntros (Hv Hrt) "(Hfn & Hset & Hcopy & Hnew & Hgrant & Hmem & Hrelease)
      Hoom Hclass Hw Hsrc".
    iDestruct (choose_array_input with "Hsrc") as (data Hdata) "Hsrc".
    iAssert (array_constructor token e api data) with "[Hfn Hset Hcopy Hmem]" as "Hcode".
    { iFrame "Hfn Hset Hmem". destruct data; done. }
    iPoseProof (wp_array_reserved token env c pool t interp cls mt e api r d src q v _ data w Hv Hrt
      with "Hcode Hnew Hgrant Hrelease Hoom Hclass Hw Hsrc") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (u) "(Hsrc & Hclass & Hout)".
    iPoseProof (restore_array_input _ _ _ _ Hdata with "Hsrc") as "Hsrc".
    iDestruct "Hout" as "[[%Hu Herr]|(%p & %Hp & Htest & Hw & Howner & Hrow)]".
    - iLeft. by iFrame.
    - iRight. iExists p. iFrame "Htest Hclass Hsrc Hw Howner".
      iSplit; first done. by iApply (as_copied_array with "Hrow").
  Qed.
End Input.
