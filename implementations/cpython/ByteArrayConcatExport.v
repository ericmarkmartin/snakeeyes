From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports BufferAccess.
From SnakeEyes.Iris Require Import Ownership BufferExports BufferAccess.
From SnakeEyes.CAPI Require Import Ssize BufferLayout BufferAccess.
From SnakeEyes.CPython Require Import ReserveCells IntegerCell ASCIIMask
  ByteArrayHeap ByteArrayConcatLength ByteArrayConcatSpan ConcatExport.

Local Open Scope Z_scope.

Section Export.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ loc (export_view Id loc)}.
  Variable d : bytearray_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Local Notation fields := (view_fields ptr id (array_auxiliary d)).
  Local Notation ticket := (export_ticket γ κ).

  Definition ac_export p x :=
    (∃ i, ⌜provider i = x ∧
      contents i = byte_buffer (array_address d x) (array_length d x) false 0⌝ ∗
      active fields ticket p i)%I.

  Lemma ac_export_length p x :
    ac_export p x -∗ ac_length p (array_length d x) ∗
      (ac_length p (array_length d x) -∗ ac_export p x).
  Proof.
    apply (concat_export_length ptr id (array_auxiliary d) ticket x
      (array_address d x) (array_length d x) false p).
  Qed.

  Lemma ac_export_span p x fraction (xs : list byte) :
    array_length d x = Z.of_nat (length xs) ->
    ac_export p x -∗ array_address d x ↦{fraction} scan_bytes xs -∗
    ac_span p (fraction, array_address d x) xs ∗
      (ac_span p (fraction, array_address d x) xs -∗
        ac_export p x ∗ array_address d x ↦{fraction} scan_bytes xs).
  Proof.
    apply (concat_export_span ptr id (array_auxiliary d) ticket x
      (array_address d x) (array_length d x) false p fraction xs).
  Qed.
End Export.
