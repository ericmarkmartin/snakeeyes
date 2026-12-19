From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import UnicodeOrder UnicodeComparePlan UnicodeCompareFrame
  UnicodeCompareInit UnicodeCompareTie UnicodeCompareInline UnicodeCompareCase UnicodeCompareLoan.

Local Open Scope Z_scope.

Section Worker.
  Context `{!refinedcG Σ}.

  (* All nine arms of the nested width switch compare exactly the
     common number of characters and return the original resources. *)
  Theorem wp_unicode_compare api e p q d r x y s t (P : iProp Σ) :
    uo_native d x s -> uo_native r y t ->
    fntbl_entry api (uo_body e) -∗ uo_support e (uo_select x y) -∗
    uo_access e p d x (character_count s) P -∗ uo_access e q r y (character_count t) P -∗
    uo_loan d r x y s t P -∗ P -∗
    WP call_pair api p q {{ v, ⌜v = i2v (compare_text s t) i32⌝ ∗ P }}.
  Proof.
    iIntros (Hs Ht) "Hfn Hlib Hs Ht Hloan HP".
    iApply (wp_uo_frame with "Hfn"). iIntros (a b f) "Hp Hq Hstack".
    iApply (wps_uo_init with "Hs Ht Hp Hq Hstack HP").
    iIntros "Hsaved Hspan Hpool HP".
    have [Hleft Hright] := uo_prefix_lengths s t.
    have Hlength := eq_trans Hleft (eq_sym Hright).
    have Hcount : Z.min (character_count s) (character_count t) =
        character_count (take (uo_common s t) s).
    { by rewrite -uo_count /character_count Hleft. }
    iEval (rewrite Hcount) in "Hspan".
    iPoseProof (uo_prefix_loan _ _ _ _ _ _ _ (uo_common s t) with "Hloan") as "Hloan".
    iApply (wps_uo_selected _ _ _ _ _ _ _ _ _ _ _ _ Hlength
      (uo_native_take _ _ _ _ Hs) (uo_native_take _ _ _ _ Ht) with "Hlib Hloan Hspan Hpool HP").
    iIntros "Hspan Hpool HP". iApply (uo_finish with "Hsaved Hspan Hpool").
    iFrame "HP". iPureIntro. by rewrite -(uo_total s t).
  Qed.
End Worker.
