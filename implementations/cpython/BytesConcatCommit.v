From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CPython Require Import ReserveCells ReleaseCode Release SharedCounts
  BytesHeap BytesSimple BytesConcatFrame BytesConcatShared BytesConcatCopied
  BytesConcatBuffer BytesConcatAccess.

Section Commit.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ nat (export_view Id Id)}.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : bytes_get_link.
  Local Notation input := (bc_input d γ κ ptr outside f).

  Definition bc_drop_code e :=
    (∃ dealloc check, fntbl_entry (bc_dec e) (impl_Py_DECREF dealloc check) ∗
      fntbl_entry check impl_snakeeyes_immortal_bit)%I.

  (* The slot owns a separate reference. The borrowed operand has a
     caller-held root, so replacing the slot cannot retire the input. *)
  Lemma bc_pinned_replace e pv x i xs w p (Φ : val -> iProp Σ) :
    bc_drop_code e -∗ pointer_word pv (ptr x) -∗ root γ x -∗ input x i xs w -∗
    (pointer_word pv p -∗ input x i xs w -∗ Φ VOID) -∗
    bc_replace e pv Φ (val_of_loc p).
  Proof.
    iIntros "(%dealloc & %check & Hdec & Hcheck) Hp Href (Hh & Hroot & Hw & Hxs) Hpost".
    iApply (bc_counted_replace with "Hdec Hcheck Hp"). iIntros "Hp".
    iApply (release_while_pinned with "Href Hroot Hw").
    iIntros "Hroot Hw". by iApply ("Hpost" with "Hp [$Hh $Hroot $Hw $Hxs]").
  Qed.
End Commit.
