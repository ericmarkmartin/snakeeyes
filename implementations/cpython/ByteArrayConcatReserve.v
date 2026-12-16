From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import GCTrackFrame NoMemoryGuard ReserveState
  ReserveHeap InitReserve UnicodeAllocation ByteArrayNewFrame ByteArrayNew
  ByteArrayNewHeader ByteArrayNewReserve ByteArrayCopyLoan ByteArrayCopyDispatch
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatRelease ByteArrayConcatOutput
  ByteArrayConcatAllocate ByteArrayConcatBoth ByteArrayConcatViews.

Local Open Scope Z_scope.

Section Reserve.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).
  Implicit Types (xs ys : list byte) (C : iProp Σ).

  (* Keep the new allocation private, with its count of one, before
     publishing it in a caller's heap. No ownership transfers on OOM. *)
  Definition ac_result a r C w xs ys v :=
    (C ∗ array_inventory a r ∗ unicode_space (recovery w)
      (λ p, heap w None ∗ array_owned token a p ∗ copied_array token p (xs ++ ys))%I v)%I.

  Lemma ac_reserve_request e s xs ys C a r d w :
    array_rt a = reserve_runtime pool -> ac_copy e = an_copy a ->
    array_calls token a (ac_from e) r d -∗ recovery_entries env c pool (an_oom a) -∗
    array_inventory a r -∗ heap w None -∗
    (ac_length (ac_va s) (Z.of_nat (length xs)) -∗
      ac_length (ac_vb s) (Z.of_nat (length ys)) -∗ ac_views e s xs ys C) -∗
    ac_request token e s (length xs) (length ys) (ac_result a r C w xs ys).
  Proof.
    iIntros (Hrt Hcopy) "(Hfn & Hset & Hcopy & Hnew & Hgrant & Hmem & Hrelease)
      Hoom Hclass Hw Hrestore". iIntros (v Hv) "Hleft Hright".
    iSpecialize ("Hrestore" with "Hleft Hright").
    iAssert (array_constructor token a (ac_from e) None) with "[Hfn Hset Hmem]" as "Hcode".
    { by iFrame "Hfn Hset Hmem". }
    iPoseProof (wp_array_reserved token env c pool t interp cls mt a (ac_from e) r d
      NULL_loc 1%Qp v _ None w Hv Hrt
      with "Hcode Hnew Hgrant Hrelease Hoom Hclass Hw []") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (u) "(_ & Hclass & Hout)".
    iDestruct "Hout" as "[[%Hu Herr]|(%p & [-> %Hp] & Htest & Hw & Howner & Hrow)]".
    - iLeft. iSplit; first done. iApply (ac_finish_views with "Hrestore").
      iIntros "HC". iFrame "HC Hclass". by iLeft; iFrame.
    - iRight. iExists p. iSplit; first done. iFrame "Htest".
      iAssert (loc_in_bounds p 0) as "#Hptr".
      { iDestruct "Hrow" as (base) "[(_ & _ & _ & _ & [#Hp _]) _]".
        iApply (loc_in_bounds_shorten with "Hp"). lia. }
      iFrame "Hrow". iEval (rewrite -Hcopy) in "Hcopy".
      iApply (ac_fill_views with "Hcopy Hrestore"). iIntros "HC Hfilled".
      iFrame "HC Hclass". iRight. iExists p. iFrame. iSplit; first done.
      by iApply wp_if_precond_alloc.
  Qed.

  Lemma ac_reserve_both e s xs ys C a r d w :
    array_rt a = reserve_runtime pool -> ac_copy e = an_copy a -> ac_oom e = an_oom a ->
    array_calls token a (ac_from e) r d -∗ recovery_entries env c pool (an_oom a) -∗
    array_inventory a r -∗ heap w None -∗ ac_views e s xs ys C -∗
    ac_both token e s (ac_result a r C w xs ys).
  Proof.
    iIntros (Hrt Hcopy Hoom) "Hcode Hoom Hclass Hw Hviews".
    iDestruct (ac_measure_views with "Hviews") as "(Hleft & Hright & Hrestore)".
    iExists (length xs), (length ys). iFrame "Hleft Hright".
    case_bool_decide.
    - iIntros "Hleft Hright". iSpecialize ("Hrestore" with "Hleft Hright").
      rewrite Hoom. iPoseProof (wp_PyErr_NoMemory_reserve with "Hoom Hw") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[_ Herr]".
      iApply (ac_finish_views with "Hrestore"). iIntros "HC".
      iFrame "HC Hclass". iLeft. iFrame. by rewrite val_to_of_loc.
    - by iApply (ac_reserve_request _ _ _ _ _ _ _ _ _ Hrt Hcopy
        with "Hcode Hoom Hclass Hw Hrestore").
  Qed.
End Reserve.
