From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Stack Branch Memory.
From SnakeEyes.CPython Require Import IntegerCell Increment MemoryGC BytesNewFrame BytesNewRow
  BytesNewAmount BytesNewMemory BytesNewInit BytesNewAllocate.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Constructor.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Err R : iProp Σ).

  Definition bytes_size_entries e :=
    (fntbl_entry (bn_size e) (bytes_size_body e) ∗ bytes_initializer e ∗
      malloc_api (aligned_ticket token) ObjectDomain (bn_alloc e))%I.

  (* The public constructor handles the size-zero singleton before
     this call. Its _PyBytes_FromSize invocation uses malloc. *)
  Theorem wp__PyBytes_FromSize e v n refs Err R :
    val_to_Z v i64 = Some (Z.of_nat n) -> (0 < n)%nat ->
    bytes_size_entries e -∗ bytes_bounds token n -∗
    low_count (bn_type e) refs -∗ bytes_paths e n Err R -∗
    WP bytes_size_call e v {{ bytes_size_result token e n refs Err R }}.
  Proof.
    iIntros (Hv Hn) "(Hfn & Hinit & Hmalloc) Hbounds Htype Hpaths".
    iApply (wp_bytes_size_frame _ _ _ _ Hv with "Hfn").
    iIntros (a b c) "Ha Hb Hc". bytes_new_jump.
    wps_bind. iApply wp_left_operand.
    iApply (wp_read_integer with "Ha"). iIntros (u Hu) "Ha".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ _ 0 _ Hu); first done. iNext.
    rewrite bool_decide_false; last lia.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    bytes_new_jump. bytes_new_jump. wps_bind.
    iApply (wp_bytes_too_many with "Ha"). iIntros "Ha".
    rewrite /bytes_paths. case_bool_decide as Hlimit.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. bytes_new_jump. wps_bind.
      iApply (wp_wand with "Hpaths"). iIntros (r) "Herr".
      iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return.
      iPoseProof (forget_integer with "Ha") as "Ha".
      iPoseProof (forget_integer with "Hb") as "Hb".
      rewrite /bytes_size_post. iFrame "Ha Hb Hc". iLeft. iFrame. by rewrite val_to_of_loc.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. bytes_new_jump.
      by iApply (wps_bytes_allocate token e a b c n refs Err R ltac:(lia) with
        "Hbounds Hinit Hmalloc Ha Hb Hc Htype Hpaths").
  Qed.
End Constructor.
