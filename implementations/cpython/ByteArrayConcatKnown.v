From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import ASCIIMask ByteArrayHeap ByteArrayAcquire
  ByteArrayConcatFrame ByteArrayConcatLength ByteArrayConcatGet ByteArrayConcatViews
  ByteArrayConcatExport ByteArrayConcatBuffer ByteArrayConcatPair.

Local Open Scope Z_scope.

Section Known.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : array_get_link.
  Local Notation state := (ac_state d γ κ ptr outside f).
  Local Notation holders := (ac_holders d γ ptr).
  Implicit Types (xs ys : list byte) (C yes no : iProp Σ) (i j : Qp).

  Definition ac_bytes x i xs := (array_address d x ↦{i} scan_bytes xs)%I.
  Definition ac_restored w x y i j xs ys C :=
    (C ∗ state w ∗ ac_bytes x i xs ∗ ac_bytes y j ys)%I.

  (* Borrow both spans after the last exporter returns. A callback may
     have changed the bytes since the first acquisition. *)
  Lemma ac_two_views e s x y i j xs ys w C (R : iProp Σ) :
    array_length d x = Z.of_nat (length xs) -> array_length d y = Z.of_nat (length ys) ->
    array_member d x = true -> array_member d y = true ->
    ac_buffer_code d f e -∗ ac_ordered (root γ x) (root γ y) C -∗ state w -∗
    ac_export d γ κ ptr (ac_va s) x -∗ ac_export d γ κ ptr (ac_vb s) y -∗
    ac_bytes x i xs -∗ ac_bytes y j ys -∗
    (C -∗ state w -∗ ac_bytes x i xs -∗ ac_bytes y j ys -∗ R) -∗ ac_views e s xs ys R.
  Proof.
    iIntros (Hn Hm Hx Hy) "#Hcode Hroots Hw Hleft Hright Hxs Hys Hnext".
    iDestruct (ac_export_span _ _ _ _ _ _ _ _ Hn with "Hleft Hxs") as "[Ha Hx]".
    iDestruct (ac_export_span _ _ _ _ _ _ _ _ Hm with "Hright Hys") as "[Hb Hy]".
    iExists (i,array_address d x),(j,array_address d y). iFrame "Ha Hb".
    iIntros "Ha Hb". iIntros (Q) "Hdone".
    iDestruct ("Hx" with "Ha") as "[Hleft Hxs]". iDestruct ("Hy" with "Hb") as "[Hright Hys]".
    iApply (ac_return_pair with "Hcode Hroots Hw Hleft Hright"); [done|done|lia|lia|].
    iIntros "HC Hw". iApply "Hdone". by iApply ("Hnext" with "HC Hw Hxs Hys").
  Qed.

  Lemma ac_known e s h k x y i j xs ys w C yes no :
    array_length d x = Z.of_nat (length xs) -> array_length d y = Z.of_nat (length ys) ->
    ac_buffer_code d f e -∗ holders h k x y C -∗ state w -∗
    ac_bytes x i xs -∗ ac_bytes y j ys -∗ ac_unused (ac_va s) -∗ ac_unused (ac_vb s) -∗
    (ac_views e s xs ys (ac_restored w x y i j xs ys C) -∗ yes) -∗
    ac_visits e s h k yes no.
  Proof.
    iIntros (Hn Hm) "#Hcode Howners Hw Hxs Hys Hleft Hright Hnext".
    iApply (ac_issue_pair with "Hcode Howners Hw Hleft Hright").
    iIntros (Hx Hy) "Hroots Hw Hleft Hright".
    iApply "Hnext".
    iApply (ac_two_views with "Hcode Hroots Hw Hleft Hright Hxs Hys"); [done|done|done|done|].
    by iIntros "$ $ $ $".
  Qed.
End Known.
