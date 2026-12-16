From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports StringMutation.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Unary Binary Forward.
From SnakeEyes.CPython Require Import SharedCounts DropContinuation AppendDelBody
  BytesHeap BytesSimple BytesConcatAccess.
Require SnakeEyes.Examples.StringMutation.Code.

Section Pinned.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ nat (export_view Id Id)}.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : bytes_get_link.
  Local Notation input := (bc_input d γ κ ptr outside f).

  (* ConcatAndDel always consumes a right reference. A separate retained
     root in input rules out a finalizer, even if concatenation failed. *)
  Lemma wp_client_concat_del_pinned client wrapper api xdec dealloc pv x i ys w (Q : iProp Σ) :
    fntbl_entry client (Code.impl_client_concat_del wrapper) -∗
    fntbl_entry wrapper (append_del_body ByteSequence api xdec) -∗
    xdecref_entries xdec dealloc -∗ root γ x -∗
    WP call_pair api pv (ptr x) {{ _, input x i ys w ∗ (input x i ys w -∗ Q) }} -∗
    WP call_pair client pv (ptr x) {{ _, Q }}.
  Proof.
    iIntros "Hclient Hwrapper Hdrop Href Hconcat".
    iApply (wp_forward_void [("receiver", PtrOp); ("value", PtrOp)] client wrapper
      [val_of_loc pv; val_of_loc (ptr x)] with "Hclient"); [check_forwarder|check_arguments|].
    iApply (wp_append_del_body with "Hwrapper").
    iApply (wp_wand with "Hconcat"). iIntros (r) "[(Hh & Hroot & Hw & Hdata) Hpost]".
    iApply (wp_xdec_nonnull with "Hdrop").
    iApply (release_while_pinned with "Href Hroot Hw"). iIntros "Hroot Hw".
    by iApply ("Hpost" with "[$Hh $Hroot $Hw $Hdata]").
  Qed.
End Pinned.
