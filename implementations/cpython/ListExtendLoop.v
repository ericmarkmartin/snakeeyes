From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch IntBranch Ssize PointerArray.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells ListCells ListSlots
  ArrayCopy ListExtendFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition extension_cursor f :=
  CopyFrame (xf_src f) (xf_dst f) (xf_i f) (xf_n f) (xf_obj f).

Lemma extension_copy_code e f :
  copy_code (extension_blocks e f) (extension_cursor f) (xe_new e).
Proof. by repeat split. Qed.

Section Copy.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition extend_refs e := @copy_refs Σ _ (xe_new e).

  Lemma extension_destination base xs cap n :
    Z.of_nat (length xs) + n ≤ cap ->
    copy_destination (base offset{void*}ₗ length xs) n
      (λ pre, list_slots token base (xs ++ pre) cap).
  Proof.
    intros Hroom pre y Hlen.
    have Hadd : (base offset{void*}ₗ length xs) offset{void*}ₗ length pre =
      base offset{void*}ₗ length (xs ++ pre).
    { by rewrite offset_loc_offset_loc length_app Nat2Z.inj_add. }
    rewrite Hadd app_assoc. apply list_slots_next. rewrite length_app. lia.
  Qed.

  Theorem wps_extension_loop e f base xs pre pending cap src frac n R Φ :
    n ≤ max_int i64 -> Z.of_nat (length xs) + n ≤ cap ->
    n = Z.of_nat (length (pre ++ pending)) ->
    pointer_word (xf_src f) src -∗
    pointer_word (xf_dst f) (base offset{void*}ₗ length xs) -∗
    number (xf_i f) (length pre) -∗ number (xf_n f) n -∗ xf_obj f ↦|void*| -∗
    pointer_array src frac (pre ++ pending) -∗ list_slots token base (xs ++ pre) cap -∗
    extend_refs e pending R -∗
    (extension_scratch f -∗ number (xf_n f) n -∗
     pointer_array src frac (pre ++ pending) -∗
     list_slots token base (xs ++ (pre ++ pending)) cap -∗ R -∗
     WPs Goto "#5" {{ extension_blocks e f, Φ }}) -∗
    WPs Goto "#3" {{ extension_blocks e f, Φ }}.
  Proof.
    intros Hfit Hcap Hlen.
    exact (wps_copy_loop _ _ _ (extension_copy_code e f) _ n _
      (extension_destination base xs cap n Hcap) pre pending src frac R Φ Hfit Hlen).
  Qed.
End Copy.
