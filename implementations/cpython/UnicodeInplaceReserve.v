From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState ReservePool
  ReserveHeap InitGraph InitReserve UnicodeUnit UnicodeMoveFrame UnicodeInplaceMath
  UnicodeInplaceStart UnicodeInplaceFinish UnicodeInplaceFields UnicodeInplaceImage
  UnicodeInplaceMemory UnicodeInplacePhysical.

Local Open Scope Z_scope.

Section Reserve.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable oom : oom_env.
  Variable gc : track_env.
  Variable env : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap oom gc env t interp cls mt).
  Local Notation failure := (recovered oom gc env t interp cls mt).

  Definition uin_error w v := (⌜v = i2v (-1) i32⌝ ∗ failure w)%I.

  (* First guard failure keeps even the old cache. Reallocation
     failure keeps only a shared cache. The final guard can instead
     signal an error on an already updated object. *)
  Definition uin_result p bits width old n d before cache w v :=
    (if decide (n > uin_limit width) then
       uin_error w v ∗ uin_header token p bits old d before cache
     else
       (uin_error w v ∗ uin_header token p bits old d before (uin_clean cache)) ∨
       ((if decide (n > uin_limit LongWidth) then uin_error w v
         else ⌜v = i2v 0 i32⌝ ∗ heap w None) ∗
        ∃ r out, ⌜r ≠ NULL_loc ∧ uin_image width n before out⌝ ∗
          uin_header token p bits n r out (uin_clean cache)))%I.

  Lemma uin_report e w Φ :
    recovery_entries oom gc env (um_error e) -∗ heap w None -∗
    (uin_error w (i2v (-1) i32) -∗ Φ (i2v (-1) i32)) -∗ uin_failure e Φ.
  Proof.
    iIntros "Hrecovery Hheap Hnext".
    iPoseProof (wp_PyErr_NoMemory_reserve with "Hrecovery Hheap") as "Herr".
    iApply (wp_wand with "Herr"). iIntros (v) "[_ Hfailure]".
    by iApply ("Hnext" with "[$Hfailure]").
  Qed.

  Lemma uin_recover e p bits width old n d before cache w (R : iProp Σ) :
    recovery_entries oom gc env (um_error e) -∗ heap w None -∗ R -∗
    uin_outcome token e p bits width old n d before cache
      (λ v, R ∗ uin_result p bits width old n d before cache w v).
  Proof.
    iIntros "Hrecovery Hheap HR".
    rewrite /uin_outcome /uin_result.
    destruct (decide (n > uin_limit width)).
    - iIntros "Hheader". iApply (uin_report with "Hrecovery Hheap").
      iIntros "Herr". by iFrame.
    - iSplit.
      + iIntros "Hheader". iApply (uin_report with "Hrecovery Hheap").
        iIntros "Herr". iFrame "HR". iLeft. by iFrame.
      + iIntros (r out Himage) "Hheader".
        rewrite /uin_final. destruct (decide (n > uin_limit LongWidth)).
        * iApply (uin_report with "Hrecovery Hheap"). iIntros "Herr".
          iFrame "HR". iRight. iFrame "Herr". iExists r, out. by iFrame.
        * iFrame "HR". iRight. iSplitL "Hheap"; first by iFrame.
          iExists r, out. by iFrame.
  Qed.
End Reserve.
