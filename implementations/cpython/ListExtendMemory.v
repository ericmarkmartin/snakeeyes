From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Indexed Memory.
From SnakeEyes.CPython Require Import MemoryGC ListSlots ListResizeFrame
  ListResize ListReallocApi ListExtendCode ListExtendFrame ListExtendSpace ListPreallocate.

Local Open Scope Z_scope.

Section Memory.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition extension_allocators e env r malloc :=
    (⌜xe_resize e = resize_api r⌝ ∗
     fntbl_entry (xe_set e) impl_Py_SET_SIZE ∗
     fntbl_entry (xe_pre e) (impl_list_preallocate_exact (resize_error r) malloc) ∗
     resize_entries env r ∗
     malloc_api (aligned_ticket token) MemDomain malloc ∗
     realloc_api (aligned_ticket token) MemDomain (resize_realloc r))%I.

  Lemma extension_space_from_memory e env r malloc p base xs cap n (R S : iProp Σ) :
    let m := Z.of_nat (length xs) in
    0 < n < max_int i64 -> 0 < m+n ≤ max_int i64 ->
    extension_allocators e env r malloc -∗ (resize_report r R ∧ S) -∗
    extension_space token e p base xs cap n R S.
  Proof.
    intros m Hn Hfit.
    iIntros "(%He & Hset & Hpre & Hresize & Hmalloc & Hrealloc) Hcase Hheader Hslots".
    iDestruct (list_slots_fit with "Hslots") as %Hcap.
    destruct (decide (base = NULL_loc)) as [->|Hbase].
    - iPoseProof (slots_address with "Hslots") as "H".
      iEval (rewrite decide_True; last done) in "H". iDestruct "H" as %[-> ->].
      iFrame "Hset". iIntros (nv Hnv).
      by iApply (wp_list_preallocate_exact _ _ _ _ _ _ _ _ _ Hnv Hn
        with "Hpre Hmalloc Hheader Hcase").
    - have Hroom : Z.of_nat (length xs) ≤ m+n by unfold m; lia.
      iPoseProof (resize_choice_from_memory token r base m (m+n) cap xs R S Hroom Hfit
        with "Hrealloc Hslots Hcase") as "Hrequest".
      iIntros (v Hv). rewrite He.
      by iApply (wp_list_resize_positive env r p base m (m+n) cap v _ _ Hv Hfit
        ltac:(unfold m; lia) ltac:(lia) with "Hresize Hheader Hrequest").
  Qed.
End Memory.
