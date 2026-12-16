From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory Unary.
From SnakeEyes.CPython Require Import ReserveCells MemoryGC GCReference Increment CountWord
  ReferenceTrace ReallocResult BytesNewFrame BytesNewRow BytesNewMemory BytesReallocFrame
  BytesReallocRequest BytesReallocCall BytesReallocInit BytesReallocPrefix BytesReallocPack
  BytesReallocUnpack.

Section Memory.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (Φ : val -> iProp Σ).

  Definition br_allocator canonical e :=
    (realloc_result (aligned_ticket token) ObjectDomain canonical (br_realloc e) ∗
      free_api (aligned_ticket token) ObjectDomain (br_free e))%I.

  Definition br_create e pv q n Φ :=
    (∃ hook, count_space q ∗ tracer_state (bn_runtime (br_new e)) hook ∗
      (pointer_word pv q -∗ low_count q 1 -∗ upper_half q -∗
        tracer_state (bn_runtime (br_new e)) hook -∗ tracer_visit hook q false (br_resume pv n Φ)))%I.

  (* The resources for reporting a failed realloc and initializing a
     moved object are alternatives. In particular both paths can use
     the same tracer field when the reporting routine needs it. *)
  Definition br_choices canonical e pv t xs n Φ :=
    ((∀ r, ⌜realloc_decode canonical r NULL_loc⌝ -∗
       ⌜has_layout_loc pv void*⌝ -∗ pv ↦ r -∗ br_nomem e Φ) ∧
     (∀ q, ⌜Z.of_nat (bytes_extent n) ≤ max_int i64⌝ -∗ br_moved token q t (take n xs) n -∗ br_create e pv q n Φ))%I.

  Lemma br_request_from_memory canonical e s pv n p t xs Φ :
    br_allocator canonical e -∗ br_initializers e -∗ bytes_bounds token n -∗
    br_block token p t xs -∗ br_choices canonical e pv t xs n Φ -∗
    br_request e s pv n p (Z.of_nat (length xs)) Φ.
  Proof.
    iIntros "[#Hapi Hfree] Hinit Hbounds (%raw & %Hbefore & Hold) Hchoices".
    iIntros (v Hv).
    iPoseProof ("Hapi" $! p v (Some raw) (Z.of_nat (bytes_extent n)) with "[] Hold") as "Hcall";
      first done.
    iApply (wp_wand with "Hcall"). iIntros (r) "(%q & %Hdecode & Hresult)".
    iExists q. iSplit; first by iPureIntro; apply Hdecode.
    iDestruct "Hresult" as "[[-> Hold]|(%data & [%Hnz %Hresize] & Hnew)]".
    - rewrite bool_decide_eq_true_2; last done. iIntros (Hpv) "Hp".
      iDestruct "Hchoices" as "[Hfail _]".
      iPoseProof (wp_free_block with "Hfree Hold") as "Hdrop".
      iApply (wp_wand with "Hdrop"). iIntros (u) "_".
      by iApply ("Hfail" with "[] [] Hp").
    - rewrite bool_decide_eq_false_2; last done.
      iAssert (loc_in_bounds q 0) as "#Hb".
      { iDestruct "Hnew" as "[_ Hdata]". by iApply heap_mapsto_loc_in_bounds_0. }
      iSplit; first done. iIntros "Hp Hs". iDestruct "Hchoices" as "[_ Hsuccess]".
      iPoseProof (br_unpack _ _ _ _ _ _ (br_prefix _ _ _ _ _ Hbefore Hresize)
        with "Hbounds Hnew") as "Hnew".
      iDestruct ("Hsuccess" with "[] Hnew") as (hook) "(Hcount & Hstate & Hvisit)".
      { iPureIntro. exact (proj2 (proj1 Hresize)). }
      by iApply (wps_br_initialize with "Hinit Hs Hp Hcount Hstate Hvisit").
  Qed.
End Memory.
