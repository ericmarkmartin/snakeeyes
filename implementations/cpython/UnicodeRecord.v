From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import UnicodeClass UnicodeInline UnicodeUnit IntegerCell.

Local Open Scope Z_scope.

Definition new_start p c := inline_data p (class_ascii c).
Definition new_extent c := ly_size (inline_layout (class_ascii c)).
Definition new_end p c n := unit_address (new_start p c) (class_width c) n.

Lemma new_start_offset p c : new_start p c = p +ₗ class_header c.
Proof. by destruct c. Qed.

Lemma new_end_offset p c n :
  new_end p c n = p +ₗ (class_header c + class_kind c * n).
Proof. by rewrite /new_end unit_offset new_start_offset shift_loc_assoc. Qed.

Section Record.
  Context `{!refinedcG Σ}.

  Definition blank_cache p := ((p +ₗ 40) ↦|it_layout i64| ∗ (p +ₗ 48) ↦|void*|)%I.
  Definition clear_cache p :=
    (integer_field (p +ₗ 40) i64 0 ∗ pointer_field (p +ₗ 48) NULL_loc)%I.

  Definition blank_trailer p c n :=
    ((new_end p c n) ↦|it_layout (unit_type (class_width c))| ∗
      if class_ascii c then emp else blank_cache p)%I.

  (* A numeric zero alone permits pointer provenance in its bytes.
     Copying the terminator to a wchar_t array exposes its exact value. *)
  Definition canonical_zero p width :=
    (⌜has_layout_loc p (it_layout (unit_type width))⌝ ∗ p ↦ i2v 0 (unit_type width))%I.

  Lemma canonical_zero_field p width :
    canonical_zero p width -∗ integer_field p (unit_type width) 0.
  Proof.
    iIntros "[%Hp Hp]". iSplit; first done. iExists (i2v 0 (unit_type width)).
    iFrame. by destruct width.
  Qed.

  Definition initialized_trailer p c n :=
    (canonical_zero (new_end p c n) (class_width c) ∗
      if class_ascii c then emp else clear_cache p)%I.

  Definition blank_flags p :=
    ((p +ₗ 16) ↦|it_layout i64| ∗ (p +ₗ 24) ↦|it_layout i64| ∗
      (p +ₗ 32) ↦|it_layout u8|)%I.

  Definition initialized_flags p c n :=
    (integer_field (p +ₗ 16) i64 n ∗ integer_field (p +ₗ 24) i64 (-1) ∗
      integer_field (p +ₗ 32) u8 (class_state c))%I.

  (* Exactly the fields written by PyUnicode_New after _PyObject_Init.
     Payload units [0,n) are untouched and can be framed. *)
  Definition blank_record p c n :=
    (loc_in_bounds p (new_extent c) ∗ blank_flags p ∗ blank_trailer p c n)%I.

  Definition initialized_record p c n :=
    (loc_in_bounds p (new_extent c) ∗ initialized_flags p c n ∗ initialized_trailer p c n)%I.

  Lemma new_start_bound p c :
    loc_in_bounds p (new_extent c) -∗ loc_in_bounds (new_start p c) 0.
  Proof.
    iIntros "#Hbound". rewrite new_start_offset.
    iApply (loc_in_bounds_offset with "Hbound"); [done| |].
    - change (p.2 ≤ p.2 + class_header c). have [-> _] := class_footprint c.
      destruct (class_ascii c); lia.
    - change (p.2 + class_header c + 0 ≤ p.2 + Z.of_nat (new_extent c)).
      have -> : Z.of_nat (new_extent c) = class_header c by destruct c. lia.
  Qed.
End Record.
