From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory.
From SnakeEyes.CPython Require Import MemoryGC ListSlots ListResizeCheck ListResizeFrame
  ListResizeTarget ListResize ListReallocApi ListSliceFrame ListSliceGate.

Local Open Scope Z_scope.

Section Shrink.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The diagnostic updates only the exception reserve. Its failure
     continuation receives the original list after physical rollback.
     Release on success receives the new header and shortened array. *)
  Lemma shrink_from_memory env r e p base n cap pre y post (R S : iProp Σ) Φ :
    sl_resize e = resize_api r -> n = Z.of_nat (length (pre ++ y :: post)) ->
    1 < n ≤ max_int i64 ->
    resize_entries env r -∗ realloc_api (aligned_ticket token) MemDomain (resize_realloc r) -∗
    (resize_report r R ∧ S) -∗
    ((R -∗ list_header p base n cap -∗ list_slots token base (pre ++ y :: post) cap -∗
        Φ (i2v (-1) i32)) ∧
     (∀ fresh, S -∗ list_header p fresh (n-1) (adjusted_capacity (n-1) cap) -∗
        list_slots token fresh (pre ++ post) (adjusted_capacity (n-1) cap) -∗
        WP call_ptr (sl_xdecref e) y {{ _, Φ (i2v 0 i32) }})) -∗
    shrink_service token e p base n cap pre y post Φ.
  Proof.
    iIntros (Hapi Hlen Hrange) "Hresize Hmem Hcase Hnext".
    iIntros (v Hv) "Hheader Hslots". rewrite Hapi.
    iDestruct (list_slots_fit with "Hslots") as %Hcap.
    have Htarget : Z.of_nat (length (pre ++ post)) ≤ n-1.
    { rewrite length_app length_cons in Hlen. rewrite length_app. lia. }
    iPoseProof (resize_target_from_memory _ _ _ _ _ _ R S Htarget ltac:(lia)
      with "Hmem Hslots Hcase") as "Hrequest".
    iPoseProof (wp_list_resize_to env r p base n (n-1) cap v _ _ Hv
      ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) with "Hresize Hheader Hrequest") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (ret) "Hresult".
    iDestruct "Hresult" as "[(-> & Hheader & Hslots & HR)|[-> Hfresh]]".
    - iExists false. iSplit; first done. iFrame "Hslots". iDestruct "Hnext" as "[Hnext _]".
      by iApply ("Hnext" with "HR Hheader").
    - iDestruct "Hfresh" as (fresh) "((Hsize & Hcap & Hitems) & Hslots & HS)".
      iExists true. iSplit; first done. iExists fresh. iFrame "Hitems".
      iIntros "Hitems". iDestruct "Hnext" as "[_ Hnext]".
      by iApply ("Hnext" with "HS [$Hsize $Hcap $Hitems] Hslots").
  Qed.
End Shrink.
