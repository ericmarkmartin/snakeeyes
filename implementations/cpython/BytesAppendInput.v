From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import ASCIIMask BytesHeap BytesSimple
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatGet ByteArrayConcatSpan
  ConcatExport BytesConcatFrame BytesConcatBuffer BytesConcatAccess BytesAppendSpan.

Local Open Scope Z_scope.

Section Input.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ nat (export_view Id Id)}.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : bytes_get_link.
  Local Notation input := (bc_input d γ κ ptr outside f).
  Implicit Types (xs : list byte) (i : Qp).

  (* The right-hand object is rooted independently of the writable
     destination. Its original count and readable fraction are restored
     after release, including on a later allocation failure. *)
  Lemma ip_get_bytes e x i xs w :
    bytes_count d x = Z.of_nat (length xs) ->
    bc_buffer_code d f (bc_buffers e) -∗ input x i xs w -∗
    ip_input e (ptr x) xs (input x i xs w).
  Proof.
    iIntros (Hn) "#Hcode (Hh & Hroot & Hw & Hxs)".
    iSplit.
    { iDestruct (known_bytes with "Hh Hw") as %(_ & Hx & Hlive).
      iDestruct (open_bytes _ _ _ _ _ _ _ _ _ _ Hx Hlive with "Hw") as "((_ & #Hb & _) & _)".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iIntros (view yes no) "Hview Hnext".
    iApply (bc_get_bytes_view with "Hcode Hh Hw Hview").
    iIntros "Hh Hw Hexport". iApply "Hnext".
    iEval (unfold bc_export) in "Hexport".
    iDestruct (concat_export_span _ _ _ _ _ _ _ _ _ _ xs Hn with "Hexport Hxs") as "[Hspan Hback]".
    iExists (i, bytes_start ptr x). iFrame "Hspan".
    iIntros "Hspan" (Q) "Hpost".
    iDestruct ("Hback" with "Hspan") as "[Hexport Hxs]".
    iApply (bc_release_bytes with "Hcode Hroot Hexport Hw"). iIntros "Hroot Hw".
    iApply "Hpost". by iFrame.
  Qed.
End Input.
