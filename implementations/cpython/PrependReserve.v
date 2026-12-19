From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CPython Require Import Thread NoMemoryCode NoMemoryGuard NoMemoryApi
  GCTrackFrame ReserveState ReservePool ReserveHeap MemoryTable MemoryFrame MemoryApi MemoryGC
  VectorDictFrame VectorDict PrependFrame PrependCopy PrependInvoke Prepend PrependVector
  PrependApi.

Local Open Scope Z_scope.

Section Services.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Variable o : oom_env.
  Variable c : track_env.
  Variable d : reserve_env.
  Variable t interp cls mt : loc.
  Local Notation pool := (reserve_heap o c d t interp cls mt).
  Local Notation raised := (recovered o c d t interp cls mt).

  (* The installed allocator family stays fixed while control is
     transferred. The allocate and free callbacks agree on tickets. *)
  Definition pp_services e (xs : list loc) : iProp Σ :=
    if bool_decide (Z.of_nat (length xs) + 1 ≤ 5) then emp%I
    else (∃ helper xdec dec inc init N tbl,
      fntbl_entry (pp_no_memory e) (impl_PyErr_NoMemory helper (get_thread c)) ∗
      reporter o helper xdec dec ∗ reserve_code o c d inc init ∗
      fntbl_entry (pp_alloc e) (memory_body (reserve_runtime d) MemDomain MallocOp) ∗
      fntbl_entry (pp_free e) (memory_body (reserve_runtime d) MemDomain FreeOp) ∗
      fixed_allocator N (reserve_runtime d) MemDomain tbl ∗
      malloc_callback (aligned_ticket token) MemDomain tbl ∗
      free_callback token MemDomain tbl)%I.

  Definition pp_choice a q xs w (Φ : val -> iProp Σ) v :=
    ((⌜v = val_of_loc NULL_loc⌝ ∗ pp_tuple a q xs ∗ raised w) ∨ Φ v)%I.

  (* An allocation failure installs the selected MemoryError on the
     same thread. A successful allocation passes the original reserve
     and clear indicator to the callee. *)
  Lemma pp_ready_reserved e a q xs w Φ A :
    pp_services e xs -∗ pool w None -∗ (pool w None -∗ A) -∗
    pp_ready token e a q xs (pp_choice a q xs w Φ) A.
  Proof.
    iIntros "Hservices Hw Hcall". rewrite /pp_services /pp_ready. case_bool_decide.
    - by iApply "Hcall".
    - iDestruct "Hservices" as (helper xdec dec inc init N tbl)
        "(Hapi & Hreport & #Hcode & Halloc & Hfree & #Htable & Hnew & Hdrop)".
      iSplitL "Halloc Hnew"; first by iApply (wp_malloc_api with "Halloc Htable Hnew").
      iSplitL "Hfree Hdrop"; first by iApply (wp_free_api with "Hfree Htable Hdrop").
      iSplit; last by iApply "Hcall".
      iIntros "Htuple". iPoseProof "Hcode" as "[(_ & _ & _ & #Hget) _]".
      iPoseProof (wp__PyThreadState_GET pool with "Hget []") as "#Hthread".
      { iApply reserve_thread_access. }
      iApply (wp_thread_forward with "Hapi Hthread Hw"). iIntros "Hw".
      iPoseProof (wp_report_reserve with "Hreport Hcode Hw") as "Hraise".
      iApply (wp_wand with "Hraise"). iIntros (r) "[_ Hraised]".
      iLeft. by iFrame.
  Qed.

  Theorem wp_prepend_reserved e api size p x a k q xs w Φ :
    pp_entries e api size -∗ pp_tuple a q xs -∗ pp_services e xs -∗ pool w None -∗
    (pool w None -∗ pp_target e t p x a k q xs Φ) -∗
    WP pp_call api t p x a k {{ pp_choice a q xs w Φ }}.
  Proof.
    iIntros "Hcode Htuple Hservices Hw Hcall".
    iApply (wp__PyObject_Call_Prepend token with "Hcode Htuple").
    iApply (pp_ready_wand token e a q xs _ (pp_target e t p x a k q xs Φ)
      with "[] [Hservices Hw Hcall]"); last first.
    { by iApply (pp_ready_reserved with "Hservices Hw Hcall"). }
    iIntros "Hinvoke" (stack u Hu) "Htuple Harray".
    iApply (wp_wand with "(Hinvoke [] Htuple Harray)"); first done.
    iIntros (v) "($ & $ & Hout)". by iRight.
  Qed.

  Theorem wp_prepend_vector_reserved {W O E} (runtime : W -> option E -> iProp Σ)
      (owned : loc -> O -> iProp Σ) env dict e api size p x a q xs w Φ :
    pp_entries e api size -∗ pp_tuple a q xs -∗ pp_services e xs -∗ pool w None -∗
    (pool w None -∗ vk_entries runtime owned env t dict (pp_invoke e) ∗
      pp_direct runtime owned p x a q xs Φ) -∗
    WP pp_call api t p x a NULL_loc {{ pp_choice a q xs w Φ }}.
  Proof.
    iIntros "Hcode Htuple Hservices Hw Hcall".
    iApply (wp_prepend_reserved with "Hcode Htuple Hservices Hw").
    iIntros "Hw". iDestruct ("Hcall" with "Hw") as "[Hdict Hdirect]".
    by iApply (pp_vector_target with "Hdict Hdirect").
  Qed.
End Services.
