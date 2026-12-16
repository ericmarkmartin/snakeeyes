From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text WideText Memory.
From SnakeEyes.CAPI Require Import Ssize WideText Memory.
From SnakeEyes.CPython Require Import MemoryGC UCS4Arithmetic WideCharFrame WideCharCall WideCharRow
  WideCharAllocate WideCharProduce WideCharNul WideCharFinish.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Buffer.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition wa_services e :=
    (wcslen_spec (wc_strlen e) ∗ Memory.free_api token MemDomain (wc_free e) ∗
     malloc_api (aligned_ticket token) MemDomain (wc_malloc e))%I.

  Lemma wps_wa_string e links f h p path width s old Φ :
    wa_services e -∗ wa_args f true h p 0 -∗
    wc_row e links h path width s -∗ count_slot p old -∗
    ((wc_row e links h path width s -∗ count_slot p old -∗
      WP Call (Val (wc_nomemory e)) [] {{ _, Φ (val_of_loc NULL_loc) }}) ∧
     (∀ d, wc_row e links h path width s -∗ wa_finish token e p d s old Φ)) -∗
    WPs Goto "#2" {{ wa_blocks e f true, wa_post f true Φ }}.
  Proof.
    iIntros "(#Hstrlen & #Hfree & #Hmalloc) Hargs Hrow Hslot Hnext".
    iAssert (⌜valid_text s⌝)%I as %Hvalid; first by iDestruct "Hrow" as "[[_ $] _]".
    iApply (wps_wa_allocate token with "Hargs Hrow []"); first by iIntros "_".
    iSplit.
    - iIntros "Hrow". iDestruct "Hnext" as "[Hfail _]". by iApply ("Hfail" with "Hrow Hslot").
    - iIntros (d) "Hrow Hready Halloc". iDestruct "Hnext" as "[_ Hok]".
      iApply (wps_wa_produce with "Hrow Hready Halloc Hslot"). iIntros "Hrow Hbuf".
      by iApply (wps_wa_finish _ _ _ _ _ _ _ _ _ Hvalid with "Hstrlen Hfree Hbuf (Hok Hrow)").
  Qed.
End Buffer.
