From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch Unary Memory StringBuffers.
From SnakeEyes.CPython Require Import Fields ReserveCells IntegerCell ReferenceWrappers Thread
  MemoryGC Increment UnicodeAllocation MemCopyModel BytesNewFrame BytesNewRow BytesNewAmount
  BytesNewInit BytesNewMemory BytesNewAllocate BytesViewRow CStringLength
  BytesStringFrame BytesStringBranch BytesStringInit.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Err R : iProp Σ).

  Definition bytes_string_result d src q bs refs Err R v :=
    (src ↦{q} terminated bs ∗ unicode_space (Err ∗ low_count (bn_type d) refs)
      (λ p, bytes_loaded token d p bs ∗ low_count (bn_type d) (incremented refs) ∗ R)%I v)%I.

  Definition bytes_string_storage d :=
    (bytes_initializer d ∗ fntbl_entry (bn_copy d) memcpy_body ∗
      malloc_api (aligned_ticket token) ObjectDomain (bn_alloc d))%I.

  (* After the two singleton checks this constructor calls the object
     allocator directly. The initialized copy includes the source NUL. *)
  Theorem wp_PyBytes_FromString_regular d api scan src q bs refs Err R :
    byte0 ∉ bs -> (2 ≤ length bs)%nat -> Z.of_nat (length bs) ≤ bytes_limit ->
    fntbl_entry api (bytes_string_body d scan) -∗ strlen_bytes scan -∗
    bytes_string_storage d -∗ bytes_bounds token (length bs) -∗
    low_count (bn_type d) refs -∗ bytes_allocate_paths d Err R -∗ src ↦{q} terminated bs -∗
    WP call_ptr api src {{ bytes_string_result d src q bs refs Err R }}.
  Proof.
    iIntros (Hno Hmany Hlimit) "Hfn Hscan (Hinit & Hcopy & #Hmalloc) Hbounds Htype Hpaths Hsrc".
    iApply (wp_bytes_string_branch _ _ _ _ _ _ _ Hno Hlimit with "Hfn Hscan Hsrc").
    rewrite /string_size_branch !decide_False; try lia.
    iIntros (a b c) "Ha Hb Hc Hsrc". bytes_new_jump.
    wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_bytes_extent_expr _ _ _ Hlimit).
    iApply (wp_read_integer with "Hb"). iIntros (u Hu) "Hb". iSplit; first done.
    iIntros (size Hsize).
    iPoseProof ("Hmalloc" $! size (Z.of_nat (bytes_extent (length bs))) with "[]") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "(%p & %Hr & Hresult)".
    iApply (wp_cast_loc _ _ _ _ Hr). iNext.
    iApply (wps_store _ _ _ PtrOp with "Hc"); first exact (val_to_loc_length r (ex_intro _ _ Hr)).
    iIntros (Hc) "Hc". wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Hc Hr with "Hc"). iIntros "Hc".
    iDestruct "Hresult" as "[->|Halloc]".
    - iDestruct "Hpaths" as "[Hfail _]".
      iApply (wp_is_null _ _ Hr). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      bytes_new_jump. wps_bind.
      iApply (wp_wand with "Hfail"). iIntros (v) "[%Hv Herr]". iApply wps_return.
      iPoseProof (forget_word with "Ha") as "Ha".
      iPoseProof (forget_integer with "Hb") as "Hb".
      iPoseProof (forget_reference _ _ _ Hc Hr with "Hc") as "Hc".
      rewrite /bytes_string_post. iFrame "Ha Hb Hc Hsrc". iLeft. by iFrame.
    - iDestruct "Halloc" as (raw [Hnz [_ [Hlen _]]]) "Hmem".
      destruct (val_of_to_loc _ _ Hr) as [->|[_ Heq]]; last contradiction.
      iAssert (loc_in_bounds p 0) as "#Hp".
      { iDestruct "Hmem" as "[_ Hbytes]". by iApply heap_mapsto_loc_in_bounds_0. }
      iApply (wp_test_nonnull with "Hp"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iAssert (bytes_raw token p (length bs)) with "[Hmem]" as "Hraw".
      { iExists raw. iFrame. by iPureIntro; apply Nat2Z.inj. }
      iPoseProof (open_bytes_new with "Hbounds Hraw") as "Hraw".
      iDestruct "Hpaths" as "[_ [Htrace Hrestore]]". bytes_new_jump.
      iApply (wps_bytes_string_initialize _ _ _ _ _ _ _ _ _ _ _ _ Hlimit
        with "Hinit Hcopy Ha Hb [$Hc] Hsrc Hraw Htype Htrace"); first done.
      iIntros "Hsrc Hloaded Htype Htrace". iFrame "Hsrc". iRight. iExists p.
      iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
      iFrame "Hloaded Htype". by iApply "Hrestore".
  Qed.
End Allocate.
