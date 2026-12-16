From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory BufferExports StringMutation.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary Forward.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck GCTrackFrame NoMemoryGuard
  ReserveState ReservePool ReserveHeap InitReserve TupleReserve
  BytesHeap BytesSimple BytesViewGuard BytesNewFrame BytesNewRow BytesNewMemory
  BytesReallocFrame BytesReallocBinding BytesReallocReserve ByteArrayConcatFrame
  BytesConcatFrame BytesConcatViews BytesConcatBuffer BytesConcatAccess BytesConcatFresh
  BytesAppendTail BytesAppendInput BytesAppendRecord BytesAppendGrow BytesAppendReserve
  DropContinuation AppendDelBody BytesConsume.
Require SnakeEyes.CPython.ProtocolCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Client.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ nat (export_view Id Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : bytes_get_link.
  Variable env : oom_env.
  Variable c : track_env.
  Variable pool : reserve_env.
  Variable thread interp cls mt : loc.
  Local Notation input := (bc_input d γ κ ptr outside f).
  Local Notation heap := (reserve_heap env c pool thread interp cls mt).
  Local Notation recovery := (recovered env c pool thread interp cls mt).
  Implicit Types (xs ys : list byte).

  Local Notation published :=
    (ip_published token d γ κ ptr outside f env c pool thread interp cls mt).

  Theorem wp_client_concat_del_private client wrapper api xdec dealloc e a get_size N tbl pv p flags xs x i ys w state :
    ip_links e a -> bn_runtime (br_new a) = reserve_runtime pool ->
    bytes_flag flags = true -> bytes_count d x = Z.of_nat (length ys) ->
    xs ≠ [] -> ys ≠ [] -> Z.of_nat (length xs + length ys) ≤ max_int i64 ->
    fntbl_entry client (Code.impl_client_concat_del wrapper) -∗
    fntbl_entry wrapper (append_del_body ByteSequence api xdec) -∗
    xdecref_entries xdec dealloc -∗ root γ x -∗
    fntbl_entry api (bc_body e) -∗
    fntbl_entry (bc_is e) (ProtocolCode.impl_Py_IS_TYPE (br_type a)) -∗
    bc_buffer_code d f (bc_buffers e) -∗ ip_copy_code e -∗
    br_bound token a (bc_resize e) get_size N tbl -∗
    bytes_bounds token (length xs + length ys) -∗
    recovery_entries env c pool (bn_oom (br_new a)) -∗
    pointer_word pv p -∗ bc_result token (br_new a) p xs -∗
    type_flags (bn_type (br_new a)) flags -∗ input x i ys w -∗ heap state None -∗
    WP call_pair client pv (ptr x) {{ _, published a pv flags xs x i ys w state }}.
  Proof.
    iIntros (Hlinks Hrt Hflag Hsize Hxs Hys Hlimit)
      "Hclient Hwrapper Hdrop Href Hapi His Hget Hcopy Hcode Hbounds Hoom Hp Hleft Hflags Hinput Hheap".
    iApply (wp_client_concat_del_pinned d γ κ ptr outside f client wrapper api xdec dealloc pv x i ys w
      with "Hclient Hwrapper Hdrop Href").
    iPoseProof (wp_concat_private token d γ κ ptr outside f env c pool thread interp cls mt
      api e a get_size N tbl pv p flags xs x i ys w state Hlinks Hrt Hflag Hsize Hxs Hys Hlimit
      with "Hapi His Hget Hcopy Hcode Hbounds Hoom Hp Hleft Hflags Hinput Hheap") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(Hflags & Hinput & Hresult)".
    iFrame "Hinput". iIntros "Hinput". by iFrame.
  Qed.
End Client.
