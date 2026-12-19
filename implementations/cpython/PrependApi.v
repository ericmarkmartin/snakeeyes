From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory.
From SnakeEyes.CPython Require Import ListSlots VectorDictFrame VectorDict MemoryGC PrependFrame
  PrependCopy PrependInvoke Prepend PrependVector PrependAllocate PrependLarge.

Local Open Scope Z_scope.

Section Prepend.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The first tuple element lives 24 bytes beyond its base. Thus
     the original object occupies more address space than its pointer
     array plus one extra word. The signed addition and the size_t
     multiplication both fit, even with a fractional read permission. *)
  Lemma pp_tuple_fits a q xs :
    pp_tuple a q xs -∗ ⌜pp_fits (length xs)⌝.
  Proof.
    iIntros "(Hheader & _ & Hitems)".
    iDestruct (loc_in_bounds_ptr_in_range with "Hheader") as %[Hstart _].
    iPoseProof (heap_mapsto_loc_in_bounds with "Hitems") as "#Hspace".
    iDestruct (loc_in_bounds_ptr_in_range with "Hspace") as %[_ Hend].
    iPureIntro. rewrite list_bytes_length in Hend.
    change (1 ≤ a.2) in Hstart.
    change (a.2 + 24 + Z.of_nat (8 * length xs)%nat ≤ 2^64 - 2) in Hend.
    change (0 ≤ Z.of_nat (8 * S (length xs))%nat ≤ 2^64 - 1). lia.
  Qed.

  (* Either the arguments fit in small_stack or we have a choice of
     continuations. In particular, a single linear service state may
     be shared between PyErr_NoMemory and the actual vector call. *)
  Definition pp_ready e a q xs Φ (target : iProp Σ) : iProp Σ :=
    if bool_decide (Z.of_nat (length xs) + 1 ≤ 5) then target
    else (malloc_api (aligned_ticket token) MemDomain (pp_alloc e) ∗
          free_api token MemDomain (pp_free e) ∗
          (pp_report e a q xs Φ ∧ target))%I.

  Lemma pp_ready_wand e a q xs Φ A B :
    (A -∗ B) -∗ pp_ready e a q xs Φ A -∗ pp_ready e a q xs Φ B.
  Proof.
    iIntros "Hstep Hready". rewrite /pp_ready. case_bool_decide.
    - by iApply "Hstep".
    - iDestruct "Hready" as "($ & $ & H)". iSplit.
      + by iDestruct "H" as "[$ _]".
      + iDestruct "H" as "[_ HA]". by iApply "Hstep".
  Qed.

  Theorem wp__PyObject_Call_Prepend e api size t p x a k q xs Φ :
    pp_entries e api size -∗ pp_tuple a q xs -∗
    pp_ready e a q xs Φ (pp_target e t p x a k q xs Φ) -∗
    WP pp_call api t p x a k {{ Φ }}.
  Proof.
    iIntros "Hcode Htuple Hnext".
    iAssert (⌜pp_fits (length xs)⌝)%I as %Hfits.
    { by iApply (pp_tuple_fits with "Htuple"). }
    iApply (wp_pp_choose with "Hcode Htuple"); first exact (proj1 (pp_sum _ Hfits)).
    rewrite /pp_ready. case_bool_decide; first done.
    iDestruct "Hnext" as "(Hmalloc & Hfree & Hcase)".
    by iApply (wps_pp_large _ _ _ _ _ _ _ _ _ _ Hfits with "Hmalloc Hfree Hcase").
  Qed.

  Theorem wp_prepend_vector_all {W O E} (runtime : W -> option E -> iProp Σ)
      (owned : loc -> O -> iProp Σ) env dict e api size t p x a q xs Φ :
    pp_entries e api size -∗ pp_tuple a q xs -∗
    pp_ready e a q xs Φ
      (vk_entries runtime owned env t dict (pp_invoke e) ∗ pp_direct runtime owned p x a q xs Φ) -∗
    WP pp_call api t p x a NULL_loc {{ Φ }}.
  Proof.
    iIntros "Hcode Htuple Hnext".
    iApply (wp__PyObject_Call_Prepend with "Hcode Htuple").
    iApply (pp_ready_wand with "[] Hnext").
    iIntros "[Hdict Hcall]". by iApply (pp_vector_target with "Hdict Hcall").
  Qed.
End Prepend.
