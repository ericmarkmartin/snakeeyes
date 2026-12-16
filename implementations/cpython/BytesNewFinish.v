From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveCells UCS4Widen
  Thread Increment UnicodeAllocation UnicodeNew BytesNewFrame BytesNewRow
  BytesNewMemory BytesNewAllocate BytesNewSize BytesNewCopy.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Finish.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ) (q : Qp) (data : option (list byte)).

  Lemma wps_bytes_finish e a b c src q n p data Φ :
    bytes_copy_entry e data -∗ pointer_word a src -∗ integer_field b i64 (Z.of_nat n) -∗
    pointer_word c p -∗ bytes_argument src q n data -∗ bytes_private token e p n -∗
    (bytes_argument src q n data -∗ bytes_record token e p n -∗ bytes_payload p n data -∗
      Φ (val_of_loc p)) -∗
    WPs Goto "#9" {{ bytes_new_blocks e a b c, bytes_new_post a b c Φ }}.
  Proof.
    iIntros "Hcopy Ha Hb Hc Harg [Hrecord Hroom] Hnext".
    bytes_new_jump. bytes_new_jump. wps_bind. iApply wp_left_operand.
    iApply (read_cursor with "Ha"). iIntros "Ha".
    destruct data as [bytes|].
    - iDestruct "Harg" as "[%Hlen Hsrc]".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hsrc") as "#Hsource".
      iApply (wp_test_nonnull with "Hsource"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      bytes_new_jump.
      iAssert (loc_in_bounds p 40) as "#Hp".
      { iDestruct "Hrecord" as "[(_ & #Hbound & _) _]". done. }
      iApply (wps_bytes_copy _ _ _ _ _ _ _ _ _ _ Hlen with "Hcopy Hp Ha Hb Hc Hsrc Hroom").
      iIntros "Hsrc Hdst". by iApply ("Hnext" with "[$Hsrc] Hrecord Hdst").
    - iDestruct "Harg" as "->". iApply (wp_is_null _ _ (val_to_of_loc NULL_loc)).
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. bytes_new_jump.
      by iApply (wps_bytes_return with "Ha Hb Hc (Hnext [//] Hrecord Hroom)").
  Qed.

  Definition bytes_allocated e src q n data refs (Err R : iProp Σ) v :=
    (bytes_argument src q n data ∗ unicode_space (Err ∗ low_count (bn_type e) refs)
      (λ p, bytes_record token e p n ∗ bytes_payload p n data ∗
        low_count (bn_type e) (incremented refs) ∗ R)%I v)%I.

  (* The public constructor returns its own literal NULL on failure,
     even if the internal helper supplied an equivalent encoding. A
     caller storing the result can therefore own a canonical slot. *)
  Definition bytes_canonical e src q n data refs Err R v :=
    (⌜∃ r, v = val_of_loc r⌝ ∗ bytes_allocated e src q n data refs Err R v)%I.

  Lemma wps_bytes_fresh_canonical e a b c src q n data refs Err R :
    (0 < n)%nat -> bytes_copy_entry e data -∗ bytes_size_entries token e -∗
    bytes_bounds token n -∗ low_count (bn_type e) refs -∗ bytes_paths e n Err R -∗
    pointer_word a src -∗ integer_field b i64 (Z.of_nat n) -∗ c ↦|void*| -∗
    bytes_argument src q n data -∗
    WPs Goto "#3" {{ bytes_new_blocks e a b c,
      bytes_new_post a b c (bytes_canonical e src q n data refs Err R) }}.
  Proof.
    iIntros (Hn) "Hcopy Hsize Hbounds Htype Hpaths Ha Hb Hc Harg".
    bytes_new_jump. wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_read_integer with "Hb"). iIntros (v Hv) "Hb".
    iApply @wp_value. simpl.
    iPoseProof (wp__PyBytes_FromSize _ _ _ _ _ _ _ Hv Hn with "Hsize Hbounds Htype Hpaths") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "Hspace".
    iApply (wp_cast_space with "Hspace"). iIntros "Hspace".
    iApply (wps_unicode_space with "Hc Hspace"). iSplit.
    - iIntros "Hc Hfail". bytes_new_jump. iApply wps_return.
      iPoseProof (forget_word with "Ha") as "Ha".
      iPoseProof (forget_integer with "Hb") as "Hb".
      rewrite /bytes_new_post /bytes_canonical /bytes_allocated. iFrame "Ha Hb Hc".
      iSplit; first by iPureIntro; exists NULL_loc. iFrame "Harg".
      iLeft. iFrame. by rewrite val_to_of_loc.
    - iIntros (p [Hnz Hc]) "Hc (Hprivate & Htype & HR)".
      iApply (wps_bytes_finish with "Hcopy Ha Hb [$Hc] Harg Hprivate"); first done.
      iIntros "Harg Hrecord Hpayload". iSplit; first by iPureIntro; exists p.
      iFrame "Harg". iRight. iExists p.
      iSplit; first done. iFrame "Hpayload Htype HR".
      iAssert (loc_in_bounds p 0) as "#Hp".
      { iDestruct "Hrecord" as "[(_ & #Hbound & _) _]".
        iApply (loc_in_bounds_shorten with "Hbound"). lia. }
      iFrame "Hrecord". by iApply wp_if_precond_alloc.
  Qed.

  Lemma wps_bytes_fresh e a b c src q n data refs Err R :
    (0 < n)%nat -> bytes_copy_entry e data -∗ bytes_size_entries token e -∗
    bytes_bounds token n -∗ low_count (bn_type e) refs -∗ bytes_paths e n Err R -∗
    pointer_word a src -∗ integer_field b i64 (Z.of_nat n) -∗ c ↦|void*| -∗
    bytes_argument src q n data -∗
    WPs Goto "#3" {{ bytes_new_blocks e a b c,
      bytes_new_post a b c (bytes_allocated e src q n data refs Err R) }}.
  Proof.
    iIntros (Hn) "Hcopy Hsize Hbounds Htype Hpaths Ha Hb Hc Harg".
    iPoseProof (wps_bytes_fresh_canonical e a b c src q n data refs Err R Hn
      with "Hcopy Hsize Hbounds Htype Hpaths Ha Hb Hc Harg") as "Hdo".
    iApply (wps_wand with "Hdo"). iIntros (v) "(Ha & Hb & Hc & _ & Hresult)".
    by iFrame.
  Qed.
End Finish.
