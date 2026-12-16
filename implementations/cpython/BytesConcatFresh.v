From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import ReserveCells Increment BytesHeap BytesSimple
  BytesNewFrame BytesNewAllocate FreshHeader BytesConcatViews BytesConcatAccess
  BytesConcatSelf.
Require SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Fresh.
  Context `{Countable Id, !objectsG Σ Id, !refinedcG Σ, !ghost_mapG Σ nat (export_view Id Id)}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable d : bytes_description Id.
  Variable γ : object_names.
  Variable κ : gname.
  Variable ptr : Id -> loc.
  Variable outside : object_heap Id -> Id -> nat.
  Variable f : bytes_get_link.
  Local Notation input := (bc_input d γ κ ptr outside f).
  Implicit Types (xs : list byte) (Err R : iProp Σ).

  Lemma bc_input_apart x i xs w a p ys :
    input x i xs w -∗ bc_result token a p ys -∗
    ⌜p.2 ≠ (ptr x).2 ∧ ∀ y, live w y -> p.2 ≠ (ptr y).2⌝.
  Proof.
    iIntros "(Hh & _ & Hw & _) [(_ & (_ & _ & Hupper & _) & _) _]".
    iDestruct (known_bytes with "Hh Hw") as %(_ & _ & Hlive).
    iDestruct "Hw" as (roots) "(_ & _ & Hrows & _)".
    iDestruct (separate_fresh_header with "Hrows Hupper") as %Hsep.
    iPureIntro. split; [apply Hsep|]; done.
  Qed.

  Definition bc_fresh pv a x i xs w refs Err R :=
    (input x i xs w ∗
      (pointer_word pv NULL_loc ∗ low_count (bn_type a) refs ∗ Err ∨
       ∃ p, ⌜p.2 ≠ (ptr x).2 ∧ ∀ y, live w y -> p.2 ≠ (ptr y).2⌝ ∗
         pointer_word pv p ∗ low_count (bn_type a) (incremented refs) ∗
         bc_result token a p (xs ++ xs) ∗ R))%I.

  Lemma bc_fresh_result pv a x i xs w refs Err R :
    bc_self_result token d γ κ ptr outside f pv a x i xs w refs Err R -∗
    bc_fresh pv a x i xs w refs Err R.
  Proof.
    iIntros "[Hinput [Hfail|(%p & Hp & Htype & Hresult & HR)]]".
    - iFrame "Hinput". by iLeft.
    - iDestruct (bc_input_apart with "Hinput Hresult") as %Hsep.
      iFrame "Hinput". iRight. iExists p. by iFrame.
  Qed.

  Theorem wp_client_concat_fresh client api e pv a x i xs w refs Err R :
    bytes_count d x = Z.of_nat (length xs) -> (0 < length xs)%nat ->
    Z.of_nat (length xs + length xs) ≤ max_int i64 ->
    fntbl_entry client (Code.impl_client_concat api) -∗
    bc_self_code token d f api e a (length xs + length xs) -∗
    pointer_word pv (ptr x) -∗ root γ x -∗ input x i xs w -∗
    low_count (bn_type a) refs -∗ bytes_paths a (length xs + length xs) Err R -∗
    WP call_pair client pv (ptr x) {{ _, bc_fresh pv a x i xs w refs Err R }}.
  Proof.
    iIntros (Hlen Hpos Hbound) "Hclient Hcode Hp Hroot Hinput Htype Hpaths".
    iPoseProof (wp_client_concat_self token d γ κ ptr outside f client api e pv a x i xs w refs Err R
      Hlen Hpos Hbound with "Hclient Hcode Hp Hroot Hinput Htype Hpaths") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hout". by iApply bc_fresh_result.
  Qed.
End Fresh.
