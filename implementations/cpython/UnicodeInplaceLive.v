From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import MemoryGC UnicodeState TruthDispatch UnicodeCacheCompare UnicodeCacheCheck
  UnicodeInplaceFields.

Section Live.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Implicit Types (state ticket : iProp Σ).

  Lemma uin_data_valid_from p n d raw cache state ticket :
    length raw ≠ 0%nat ->
    ⊢ valid_pointer (uin_view token p n d raw cache state ticket) d.
  Proof.
    iIntros (Hraw) "!> (_ & _ & _ & [_ Hbytes] & _)".
    iSplit; first by iApply heap_mapsto_loc_in_bounds_0.
    by iApply (heap_mapsto_alive with "Hbytes").
  Qed.

  Lemma uin_cache_valid_from p n d raw cache state ticket :
    length raw ≠ 0%nat ->
    ⊢ □ (⌜uin_cache_ptr d cache ≠ NULL_loc⌝ -∗
       valid_pointer (uin_view token p n d raw cache state ticket) (uin_cache_ptr d cache)).
  Proof.
    iIntros (Hraw) "!> %Hlive". destruct cache as [| |k size bytes]; first done.
    - by iApply uin_data_valid_from.
    - iIntros "!> (_ & _ & _ & _ & [_ %Hsize] & _ & Hbytes)".
      iSplit; first by iApply heap_mapsto_loc_in_bounds_0.
      by iApply (heap_mapsto_alive with "Hbytes").
  Qed.

  (* Pointer equality on two non-null values compares addresses.
     The side-buffer case therefore uses distinct addresses, even
     when the allocation tickets already have distinct domains. *)
  Lemma uin_tests_from p n d raw cache state ticket :
    uin_storage token p n d raw cache state ticket -∗
    ⌜cache_shared (uin_cache_ptr d cache) d = uin_shared cache ∧
     cache_separate false (uin_cache_ptr d cache) d = uin_separate cache⌝.
  Proof.
    iIntros "(_ & _ & [_ Hbytes] & Hside)".
    iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes") as "#Hb".
    iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[x Hx].
    have Hd : d ≠ NULL_loc by intros ->.
    rewrite /cache_shared /cache_separate.
    destruct cache as [| |k size bytes]; cbn [uin_cache_ptr uin_shared uin_separate].
    - iPureIntro. rewrite bool_decide_eq_true_2 // (bool_decide_eq_false_2 _ Hd).
      by rewrite (bool_decide_eq_false_2 (NULL_loc ≠ NULL_loc) (λ H, H eq_refl)).
    - iPureIntro. rewrite (bool_decide_eq_false_2 _ Hd).
      by rewrite bool_decide_eq_true_2 // (bool_decide_eq_true_2 _ Hd)
        (bool_decide_eq_false_2 (d.2 ≠ d.2) (λ H, H eq_refl)).
    - iDestruct "Hside" as "([%Haddr _] & _ & Hbytes')".
      iDestruct (heap_mapsto_loc_in_bounds_0 with "Hbytes'") as "#Hb'".
      iDestruct (loc_in_bounds_has_alloc_id with "Hb'") as %[y Hy].
      have Hk : k ≠ NULL_loc by intros ->.
      iPureIntro. rewrite (bool_decide_eq_false_2 _ Hk) (bool_decide_eq_false_2 _ Haddr).
      by rewrite !bool_decide_eq_true_2.
  Qed.

  Lemma uin_data_valid p bits n d raw cache :
    length raw ≠ 0%nat ->
    ⊢ valid_pointer (uin_row token p bits n d raw cache) d.
  Proof. apply (uin_data_valid_from p n d raw cache (state_byte p bits)
      (aligned_ticket token ObjectDomain d (length raw))). Qed.

  Lemma uin_cache_valid p bits n d raw cache :
    length raw ≠ 0%nat ->
    ⊢ □ (⌜uin_cache_ptr d cache ≠ NULL_loc⌝ -∗
       valid_pointer (uin_row token p bits n d raw cache) (uin_cache_ptr d cache)).
  Proof. apply (uin_cache_valid_from p n d raw cache (state_byte p bits)
      (aligned_ticket token ObjectDomain d (length raw))). Qed.

  Lemma uin_tests p bits n d raw cache :
    uin_fields token p bits n d raw cache -∗
    ⌜cache_shared (uin_cache_ptr d cache) d = uin_shared cache ∧
     cache_separate false (uin_cache_ptr d cache) d = uin_separate cache⌝.
  Proof. apply (uin_tests_from p n d raw cache (state_byte p bits)
      (aligned_ticket token ObjectDomain d (length raw))). Qed.
End Live.
