From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch Memory.
From SnakeEyes.CPython Require Import Fields IntegerCell ReserveCells ReferenceWrappers
  MemoryGC GCReference Increment Thread UnicodeAllocation UnicodeSized
  BytesNewFrame BytesNewRow BytesNewInit BytesNewAmount BytesNewMemory.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Allocate.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Err R : iProp Σ).

  (* Allocation and overflow are mutually exclusive. The memory
     error reporter and successful initialization can both need the
     tracer field, so their alternatives are also additive. *)
  Definition bytes_allocate_paths e Err R :=
    ((WP Call (Val (bn_oom e)) [] {{ v, ⌜val_to_loc v = Some NULL_loc⌝ ∗ Err }}) ∧
      (tracer_disabled (bn_runtime e) ∗ (tracer_disabled (bn_runtime e) -∗ R)))%I.

  Definition bytes_paths e n Err R :=
    (if bool_decide (Z.of_nat n > bytes_limit)
     then WP text_set (bn_set e) (bn_overflow e) (bn_overflow_msg e) {{ _, Err }}
     else bytes_allocate_paths e Err R)%I.

  Definition bytes_size_result e n refs Err R :=
    unicode_space (Err ∗ low_count (bn_type e) refs)
      (λ p, bytes_private token e p n ∗ low_count (bn_type e) (incremented refs) ∗ R)%I.

  Lemma wps_bytes_allocate e a b c n refs Err R :
    Z.of_nat n ≤ bytes_limit -> bytes_bounds token n -∗
    bytes_initializer e -∗ malloc_api (aligned_ticket token) ObjectDomain (bn_alloc e) -∗
    integer_field a i64 (Z.of_nat n) -∗ integer_field b i32 0 -∗ c ↦|void*| -∗
    low_count (bn_type e) refs -∗ bytes_allocate_paths e Err R -∗
    WPs Goto "#2" {{ bytes_size_blocks e a b c,
      bytes_size_post a b c (bytes_size_result e n refs Err R) }}.
  Proof.
    iIntros (Hlimit) "Hbounds Hinit #Hmalloc Ha Hb Hc Htype Hpaths".
    bytes_new_jump.
    iApply (wps_if_flag _ false with "Hb"). iIntros "Hb". bytes_new_jump.
    wps_bind. iApply wp_operand. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_bytes_amount _ _ _ Hlimit with "Ha"). iIntros (size Hsize) "Ha".
    iPoseProof ("Hmalloc" $! size (Z.of_nat (bytes_extent n)) with "[]") as "Hcall"; first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "(%p & %Hr & Hresult)".
    iApply (wp_cast_loc _ _ _ _ Hr). iNext.
    iApply (wps_store _ _ _ PtrOp with "Hc"); first exact (val_to_loc_length r (ex_intro _ _ Hr)).
    iIntros (Hc) "Hc". bytes_new_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_reference_load _ _ _ _ Hc Hr with "Hc"). iIntros "Hc".
    iDestruct "Hresult" as "[->|Halloc]".
    - iDestruct "Hpaths" as "[Hfail _]".
      iApply (wp_is_null _ _ Hr). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      bytes_new_jump. wps_bind.
      iApply (wp_wand with "Hfail"). iIntros (v) "[%Hv Herr]". iApply wps_return.
      iPoseProof (forget_integer with "Ha") as "Ha".
      iPoseProof (forget_integer with "Hb") as "Hb".
      iPoseProof (forget_reference _ _ _ Hc Hr with "Hc") as "Hc".
      rewrite /bytes_size_post. iFrame "Ha Hb Hc". iLeft. by iFrame.
    - iDestruct "Halloc" as (raw [Hnz [_ [Hlen _]]]) "Hmem".
      destruct (val_of_to_loc _ _ Hr) as [->|[_ Heq]]; last contradiction.
      iAssert (loc_in_bounds p 0) as "#Hp".
      { iDestruct "Hmem" as "[_ Hbytes]". by iApply heap_mapsto_loc_in_bounds_0. }
      iApply (wp_test_nonnull with "Hp"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iAssert (bytes_raw token p n) with "[Hmem]" as "Hraw".
      { iExists raw. iFrame. by iPureIntro; apply Nat2Z.inj. }
      iPoseProof (open_bytes_new with "Hbounds Hraw") as "Hraw".
      iDestruct "Hpaths" as "[_ [Htrace Hrestore]]".
      iApply (wps_bytes_initialize with "Hinit Ha Hb [$Hc] Hraw Htype Htrace"); first done.
      iIntros "Hprivate Htype Htrace". iRight. iExists p.
      iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
      iFrame "Hprivate Htype". by iApply "Hrestore".
  Qed.
End Allocate.
