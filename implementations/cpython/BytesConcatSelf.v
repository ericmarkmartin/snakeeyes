From iris.base_logic.lib Require Import ghost_map.
From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Objects Memory BufferExports.
From SnakeEyes.Iris Require Import Ownership.
From SnakeEyes.CAPI Require Import Binary.
From SnakeEyes.CPython Require Import ReserveCells Increment SharedCounts BytesHeap BytesSimple
  BytesNewFrame BytesNewAllocate ByteArrayConcatFrame BytesConcatFrame BytesConcatShared
  BytesConcatCopied BytesConcatViews BytesConcatRegular BytesConcatBuffer BytesConcatAccess
  BytesConcatCommit.
Require SnakeEyes.CPython.TupleNewCode SnakeEyes.Examples.StringMutation.Code.

Local Open Scope Z_scope.

Section Self.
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

  Definition bc_self_code api e a n :=
    (fntbl_entry api (bc_body e) ∗ fntbl_entry (bc_count e) TupleNewCode.impl_Py_REFCNT ∗
      fntbl_entry (bc_concat e) (bc_copy_body e) ∗ bc_drop_code e ∗
      bc_buffer_code d f (bc_buffers e) ∗ bc_copy_entries token e a n)%I.

  Definition bc_self_result pv a x i xs w refs Err R :=
    (input x i xs w ∗
      (pointer_word pv NULL_loc ∗ low_count (bn_type a) refs ∗ Err ∨
       ∃ p, pointer_word pv p ∗ low_count (bn_type a) (incremented refs) ∗
         bc_result token a p (xs ++ xs) ∗ R))%I.

  Lemma bc_self_publish e pv a x i xs w refs Err R :
    bc_drop_code e -∗ pointer_word pv (ptr x) -∗ root γ x -∗
    bc_publish token a refs (xs ++ xs) (input x i xs w) Err R
      (bc_replace e pv (λ _, bc_self_result pv a x i xs w refs Err R)).
  Proof.
    iIntros "Hdrop Hp Href". iSplit.
    - iIntros "Hinput Herr Htype".
      iApply (bc_pinned_replace with "Hdrop Hp Href Hinput").
      iIntros "Hp Hinput". iFrame "Hinput". iLeft. by iFrame.
    - iIntros (p) "Hinput HR Htype Hresult".
      iApply (bc_pinned_replace with "Hdrop Hp Href Hinput").
      iIntros "Hp Hinput". iFrame "Hinput". iRight. iExists p. by iFrame.
  Qed.

  Theorem wp_client_concat_self client api e pv a x i xs w refs Err R :
    bytes_count d x = Z.of_nat (length xs) -> (0 < length xs)%nat ->
    Z.of_nat (length xs + length xs) ≤ max_int i64 ->
    fntbl_entry client (Code.impl_client_concat api) -∗
    bc_self_code api e a (length xs + length xs) -∗
    pointer_word pv (ptr x) -∗ root γ x -∗ input x i xs w -∗
    low_count (bn_type a) refs -∗ bytes_paths a (length xs + length xs) Err R -∗
    WP call_pair client pv (ptr x) {{ _, bc_self_result pv a x i xs w refs Err R }}.
  Proof.
    iIntros (Hn Hpos Hbound)
      "Hclient (Hfn & Hcount & Hcopy & Hdrop & Hbuffer & Hentries) Hp Href
       (Hh & Hroot & Hw & Hxs) Htype Hpaths".
    iDestruct (shared_count_loan with "Href Hroot Hw") as
      "(Href & Hroot & %n & %Hmany & Hlo & Hhi & Hback)".
    iAssert (loc_in_bounds (ptr x) 0) as "#Hq".
    { iDestruct "Hlo" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iApply (wp_client_concat_copied _ _ _ _ _ _ _ emp%I false _ (or_intror eq_refl)
      with "Hclient Hfn Hcount [] Hcopy Hp Hq Hlo Hhi []"); [|done|].
    { iIntros "!>" (Hone). lia. }
    iIntros "Hlo Hhi _ Hp". iIntros (s) "Hleft Hright".
    iPoseProof ("Hback" with "Hlo Hhi") as "Hw".
    iApply (bc_visit_self with "Hbuffer [$Hh $Hroot $Hw $Hxs] Hleft Hright"); first done.
    iIntros "Hviews".
    iApply (bc_regular_views with "Hentries Htype Hpaths Hviews"); [done|done|done|].
    by iApply (bc_self_publish with "Hdrop Hp Href").
  Qed.
End Self.
