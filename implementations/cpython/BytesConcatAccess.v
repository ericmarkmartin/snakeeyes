From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import ASCIIMask BytesHeap BytesSimple
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatGet ByteArrayConcatViews
  ConcatExport BytesConcatBuffer.

Local Open Scope Z_scope.

Section Self.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ nat (export_view Id Id)}.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : bytes_get_link.
  Local Notation state := (bc_heap d γ κ ptr outside f).
  Local Notation receiver := (bytes_receiver d γ ptr).
  Implicit Types (xs : list byte) (C yes no : iProp Σ) (i : Qp).

  Definition bc_input x i xs w :=
    (receiver (ptr x) x ∗ root γ x ∗ state w ∗ bytes_start ptr x ↦{i} scan_bytes xs)%I.

  (* Two separate descriptors export one object. Each acquisition
     clones a root, and the caller's retained root protects both
     releases. Only the source byte permission is split. *)
  Lemma bc_self_views b s x i xs w C :
    bytes_count d x = Z.of_nat (length xs) ->
    bc_buffer_code d f b -∗ bc_input x i xs w -∗
    bc_export d γ κ ptr (ac_va s) x -∗ bc_export d γ κ ptr (ac_vb s) x -∗
    (bc_input x i xs w -∗ C) -∗ ac_views b s xs xs C.
  Proof.
    iIntros (Hn) "#Hcode (Hh & Hroot & Hw & [Hx Hy]) Hleft Hright Hpost".
    iEval (unfold bc_export) in "Hleft". iEval (unfold bc_export) in "Hright".
    iDestruct (concat_export_span _ _ _ _ _ _ _ _ _ _ xs Hn with "Hleft Hx") as "[Ha Hx]".
    iDestruct (concat_export_span _ _ _ _ _ _ _ _ _ _ xs Hn with "Hright Hy") as "[Hb Hy]".
    iExists ((i/2)%Qp,bytes_start ptr x), ((i/2)%Qp,bytes_start ptr x). iFrame "Ha Hb".
    iIntros "Ha Hb". iIntros (Q) "Hdone".
    iDestruct ("Hx" with "Ha") as "[Hleft Hxs]". iDestruct ("Hy" with "Hb") as "[Hright Hys]".
    iApply (bc_close_bytes with "Hcode Hroot Hleft Hw"); first lia. iIntros "Hroot Hw".
    iApply (bc_close_bytes with "Hcode Hroot Hright Hw"); first lia. iIntros "Hroot Hw".
    iApply "Hdone". iApply "Hpost". iFrame "Hh Hroot Hw". by iSplitL "Hxs".
  Qed.

  Lemma bc_visit_self b s x i xs w yes no :
    bytes_count d x = Z.of_nat (length xs) ->
    bc_buffer_code d f b -∗ bc_input x i xs w -∗
    ac_unused (ac_va s) -∗ ac_unused (ac_vb s) -∗
    (ac_views b s xs xs (bc_input x i xs w) -∗ yes) -∗
    ac_visits b s (ptr x) (ptr x) yes no.
  Proof.
    iIntros (Hn) "#Hcode (Hh & Hroot & Hw & Hxs) Hleft Hright Hpost".
    iApply (bc_get_bytes with "Hcode Hh Hw Hleft"). iIntros "Hh Hw Hleft".
    iApply (bc_get_bytes with "Hcode Hh Hw Hright"). iIntros "Hh Hw Hright".
    iApply "Hpost".
    iApply (bc_self_views with "Hcode [$Hh $Hroot $Hw $Hxs] Hleft Hright"); first done.
    by iIntros "$".
  Qed.
End Self.
