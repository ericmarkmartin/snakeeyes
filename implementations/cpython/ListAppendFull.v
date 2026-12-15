From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck Increment CountWord
  ListCells ListTake ListAppend ListGrowth ListResizeFrame ListRollback ListGrow.

Local Open Scope Z_scope.

Section FullList.
  Context `{!refinedcG Σ}.
  Implicit Types (R : iProp Σ) (K : loc -> iProp Σ).

  Lemma resize_request_mono e base m R K R' K' :
    resize_request e base m R K -∗
    ((R -∗ R') ∧ (∀ fresh, K fresh -∗ K' fresh)) -∗
    resize_request e base m R' K'.
  Proof.
    iIntros "Hrequest Hnext". rewrite /resize_request.
    destruct (decide (fits_slots m)).
    - iIntros (v Hv).
      iPoseProof ("Hrequest" $! v with "[]") as "Hcall"; first done.
      iApply (wp_wand with "Hcall"). iIntros (r) "Hresult".
      iDestruct "Hresult" as (fresh Hr) "Heffect". iExists fresh. iSplit; first done.
      rewrite /resize_effect. destruct (decide (fresh = NULL_loc)).
      + iDestruct "Hnext" as "[Hbad _]".
        iApply (wp_wand with "Heffect"). by iIntros (ignored) "HR"; iApply "Hbad".
      + iDestruct "Hnext" as "[_ Hgood]". iDestruct "Heffect" as "[$ HK]". by iApply "Hgood".
    - iDestruct "Hnext" as "[Hbad _]".
      iApply (wp_wand with "Hrequest"). by iIntros (ignored) "HR"; iApply "Hbad".
  Qed.

  Definition resized_list e base n R K :=
    resize_request e base (grown_slots (n+1)) R
      (λ fresh, ((fresh offset{void*}ₗ n) ↦|void*| ∗ K fresh)%I).

  Definition append_full_post p t flags q k base n R K v : iProp Σ :=
    (object_type p t ∗ type_flags t flags ∗
     grow_result p q base n (low_count q (rollback_count k) ∗ upper_half q ∗ R)
       (λ fresh, low_count q (incremented k) ∗ upper_half q ∗ K fresh) v)%I.

  Theorem wp_PyList_Append_full env e api p t flags q k base n R K :
    feature flags (1 ≪ 25) = true -> 0 < k ≤ max_int u32 -> 0 < n+1 ≤ max_int i64 ->
    append_entries env api -∗ grow_entries env e -∗ rollback_entries e k -∗
    object_type p t -∗ type_flags t flags -∗ low_count q k -∗ upper_half q -∗
    list_header p base n n -∗ resized_list e base n R K -∗
    WP call_pair api p q {{ append_full_post p t flags q k base n R K }}.
  Proof.
    iIntros (Hflag Hk Hx) "#Hentries #Hgrow Hrollback Hp Hflags Hcount Hhi
      (Hn & Hcap & Hitems) Hrequest".
    iAssert (loc_in_bounds q 0) as "#Hq".
    { iDestruct "Hcount" as "[#Hbounds _]". iApply (loc_in_bounds_shorten with "Hbounds"). lia. }
    iApply (wp_PyList_Append_valid _ _ _ _ _ _ _ _ _ Hflag with "Hentries Hp Hflags Hq Hn Hcap").
    iIntros "#Hinc Hp Hflags". iPoseProof (wp_Py_INCREF with "Hinc Hcount") as "Hretain".
    iApply (wp_wand with "Hretain"). iIntros (ignored) "Hcount".
    rewrite /take_continuation decide_False; last lia. iIntros "Hn Hcap".
    iAssert (grow_request e q base n (low_count q (rollback_count k) ∗ upper_half q ∗ R)%I
      (λ fresh, (low_count q (incremented k) ∗ upper_half q ∗ K fresh)%I))
      with "[Hrequest Hcount Hhi Hrollback]" as "Hreq".
    { iApply (resize_request_mono with "Hrequest"). iSplit.
      - iIntros "HR". iPoseProof (wp_append_rollback _ _ _ Hk with "Hrollback Hcount Hhi") as "Hdec".
        iApply (wp_wand with "Hdec"). iIntros (r) "[Hcount Hhi]". by iFrame.
      - iIntros (fresh) "[Hslot HK]". by iFrame. }
    iPoseProof (wp__PyList_AppendTakeRefListResize _ _ _ _ _ _ _ _ Hx
      with "Hgrow [$Hn $Hcap $Hitems] Hreq") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hresult".
    rewrite /append_status /append_full_post. iFrame "Hp Hflags".
    iDestruct "Hresult" as "[[-> Hbad]|[-> Hok]]".
    - iSplit; first by iPureIntro; exists (-1). iLeft. by iFrame.
    - iSplit; first by iPureIntro; exists 0. iRight. by iFrame.
  Qed.
End FullList.
