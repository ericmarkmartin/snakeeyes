From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText.
From SnakeEyes.CAPI Require Import WideText.
From SnakeEyes.CPython Require Import MemCompareAccess MemCompareScan MemCompareUnits
  UnicodeCompareWords.

Local Open Scope Z_scope.

(* wchar_t is a signed 32-bit integer on the pinned target. *)
Definition wmemcmp_body := cmp_body i32.

Lemma cmp_wchar_fits s :
  valid_text s -> Forall (cmp_fits i32 (λ c, i2v c i32) id) s.
Proof.
  intros Hvalid. eapply Forall_impl; [exact Hvalid|]. intros c Hc.
  have Hfit : c ∈ i32 by change (-2^31 ≤ c ≤ 2^31-1); rewrite /codepoint in Hc; lia.
  split; last done. destruct (val_of_Z_is_Some None i32 c Hfit) as [v Hv].
  rewrite /i2v Hv /=. by eapply val_to_of_Z.
Qed.

Section Library.
  Context `{!refinedcG Σ}.

  Theorem wp_wmemcmp api :
    fntbl_entry api wmemcmp_body -∗ wide_compare api.
  Proof.
    iIntros "#Hentry !>" (p q nv α β xs ys Hlen Hxs Hys Hp Hq Hn) "Hx Hy".
    iPoseProof (wp_compare_elements api i32 (λ c, i2v c i32) id p q nv α β xs ys
      Hp Hq (cmp_wchar_fits xs Hxs) (cmp_wchar_fits ys Hys) Hlen Hn
      with "Hentry Hx Hy") as "Hrun".
    by iEval (rewrite !list_fmap_id) in "Hrun".
  Qed.
End Library.
