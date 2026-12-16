From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory BufferExports StringMutation.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary Forward.
From SnakeEyes.CPython Require Import ReserveCells SequenceCheck BytesHeap BytesSimple
  BytesViewGuard BytesNewFrame BytesReallocFrame BytesConcatFrame BytesConcatViews
  BytesConcatBuffer BytesConcatAccess BytesAppendTail BytesAppendInput BytesAppendRecord
  BytesAppendEmpty DropContinuation AppendDelBody BytesConsume.
Require SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Empty.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ nat (export_view Id Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : bytes_get_link.
  Local Notation input := (bc_input d γ κ ptr outside f).

  Definition ip_unchanged a pv p flags xs x i w :=
    (pointer_word pv p ∗ bc_result token (br_new a) p xs ∗
      type_flags (bn_type (br_new a)) flags ∗ input x i [] w)%I.

  Theorem wp_client_concat_unchanged client api e a get_size pv p flags xs x i w :
    bytes_flag flags = true -> bytes_count d x = 0 ->
    fntbl_entry client (Code.impl_client_concat api) -∗
    ip_entries api e a get_size -∗ ip_copy_code e -∗ bc_buffer_code d f (bc_buffers e) -∗
    ip_unchanged a pv p flags xs x i w -∗
    WP call_pair client pv (ptr x) {{ _, ip_unchanged a pv p flags xs x i w }}.
  Proof.
    iIntros (Hflag Hsize) "Hclient Hapi Hcopy Hget (Hp & Hleft & Hflags & Hinput)".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client api
      [val_of_loc pv; val_of_loc (ptr x)] with "Hclient"); [check_forwarder|check_arguments|].
    iApply (wp_PyBytes_Concat_unchanged with "Hapi Hcopy Hp Hleft Hflags [Hget Hinput]"); first done.
    by iApply (ip_get_bytes with "Hget Hinput").
  Qed.

  Theorem wp_client_concat_del_unchanged client wrapper api xdec dealloc e a get_size pv p flags xs x i w :
    bytes_flag flags = true -> bytes_count d x = 0 ->
    fntbl_entry client (Code.impl_client_concat_del wrapper) -∗
    fntbl_entry wrapper (append_del_body ByteSequence api xdec) -∗
    xdecref_entries xdec dealloc -∗ root γ x -∗
    ip_entries api e a get_size -∗ ip_copy_code e -∗ bc_buffer_code d f (bc_buffers e) -∗
    ip_unchanged a pv p flags xs x i w -∗
    WP call_pair client pv (ptr x) {{ _, ip_unchanged a pv p flags xs x i w }}.
  Proof.
    iIntros (Hflag Hsize) "Hclient Hwrapper Hdrop Href Hapi Hcopy Hget (Hp & Hleft & Hflags & Hinput)".
    iApply (wp_client_concat_del_pinned d γ κ ptr outside f client wrapper api xdec dealloc pv x i [] w
      with "Hclient Hwrapper Hdrop Href").
    iPoseProof (ip_get_bytes d γ κ ptr outside f e x i [] w Hsize with "Hget Hinput") as "Hright".
    iPoseProof (wp_PyBytes_Concat_unchanged _ _ _ _ _ _ _ _ _ _ _ Hflag
      with "Hapi Hcopy Hp Hleft Hflags Hright") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (r) "(Hp & Hleft & Hflags & Hinput)".
    iFrame "Hinput". iIntros "Hinput". by iFrame.
  Qed.
End Empty.
