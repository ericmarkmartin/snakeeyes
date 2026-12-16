From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary Memory.
From SnakeEyes.CPython Require Import ReserveCells Increment MemoryGC MemoryTable MemoryFrame
  MemoryApi GCTrackFrame NoMemoryGuard ReserveState ReservePool ReserveHeap InitReserve
  TupleReserve UTF8FillCode MemCopyModel BytesHeap BytesSimple BytesNewFrame BytesNewRow
  BytesNewMemory BytesNewInit BytesNewAllocate BytesGrowth ByteArrayConcatFrame
  BytesConcatFrame BytesConcatViews BytesConcatBuffer BytesConcatAccess BytesConcatCommit
  BytesConcatSelf BytesConcatFresh.
Require SnakeEyes.CPython.TupleNewCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Reserve.
  Context `{!refinedcG Σ}.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation heap := (reserve_heap env c pool t interp cls mt).
  Local Notation recovery := (recovered env c pool t interp cls mt).

  Lemma bc_reserved_paths a n w :
    bn_runtime a = reserve_runtime pool -> Z.of_nat n ≤ bytes_limit ->
    recovery_entries env c pool (bn_oom a) -∗ heap w None -∗
    bytes_paths a n (recovery w) (heap w None).
  Proof.
    iIntros (Hrt Hlimit) "Hoom Hheap".
    rewrite /bytes_paths bool_decide_false; last lia. iSplit.
    - iPoseProof (wp_PyErr_NoMemory_reserve with "Hoom Hheap") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "[-> $]". by rewrite val_to_of_loc.
    - rewrite Hrt. by iApply lend_tracer.
  Qed.

  Context `{Countable Id, !objectsG Σ Id, !ghost_mapG Σ nat (export_view Id Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : bytes_get_link.

  Lemma bc_self_dispatch api e a n N tbl :
    (7 ≤ n)%nat ->
    fntbl_entry api (bc_body e) -∗ fntbl_entry (bc_count e) TupleNewCode.impl_Py_REFCNT -∗
    fntbl_entry (bc_concat e) (bc_copy_body e) -∗ bc_drop_code e -∗
    bc_buffer_code d f (bc_buffers e) -∗
    fntbl_entry (ac_from (bc_buffers e)) (bytes_new_body a) -∗
    fntbl_entry (bn_size a) (bytes_size_body a) -∗ bytes_initializer a -∗
    fntbl_entry (bn_alloc a) (memory_body (bn_runtime a) ObjectDomain MallocOp) -∗
    fixed_allocator N (bn_runtime a) ObjectDomain tbl -∗
    malloc_callback (aligned_ticket token) ObjectDomain tbl -∗
    fntbl_entry (bc_start e) impl_PyBytes_AS_STRING -∗
    fntbl_entry (ac_copy (bc_buffers e)) memcpy_body -∗
    bc_self_code token d f api e a n.
  Proof.
    iIntros (Hn) "Hapi Hcount Hcopy Hdrop Hbuffer Hctor Hsize Hinit Halloc Htable Hmalloc Hstart Hmem".
    iPoseProof (dispatch_bytes_new with "Hctor Hsize Hinit Halloc Htable Hmalloc") as "Hnew".
    rewrite /bc_self_code /bc_copy_entries. iFrame. by iApply bytes_bounds_large.
  Qed.

  Theorem wp_client_concat_reserved client api e pv a x i (xs : list byte) w refs pool_state :
    bn_runtime a = reserve_runtime pool ->
    bytes_count d x = Z.of_nat (length xs) -> (0 < length xs)%nat ->
    Z.of_nat (length xs + length xs) ≤ bytes_limit ->
    fntbl_entry client (Code.impl_client_concat api) -∗
    bc_self_code token d f api e a (length xs + length xs) -∗
    recovery_entries env c pool (bn_oom a) -∗
    pointer_word pv (ptr x) -∗ root γ x -∗ bc_input d γ κ ptr outside f x i xs w -∗
    low_count (bn_type a) refs -∗ heap pool_state None -∗
    WP call_pair client pv (ptr x) {{ _, bc_fresh token d γ κ ptr outside f pv a x i xs w refs
      (recovery pool_state) (heap pool_state None) }}.
  Proof.
    iIntros (Hrt Hlen Hpos Hlimit) "Hclient Hcode Hoom Hp Hroot Hinput Htype Hheap".
    iApply (wp_client_concat_fresh with "Hclient Hcode Hp Hroot Hinput Htype [Hoom Hheap]");
      [done|done|rewrite /bytes_limit in Hlimit; lia|].
    by iApply (bc_reserved_paths with "Hoom Hheap").
  Qed.
End Reserve.
