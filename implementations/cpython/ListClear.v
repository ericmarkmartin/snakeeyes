From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary Indexed Memory Stack Branch IntBranch Ssize.
From SnakeEyes.CPython Require Import Fields Payload ReserveCells ListCells ListWrite
  ListResizeFrame ListSlots ListClearCode MemoryGC Thread ListClearFrame
  ListClearHeader ListClearLoop ListClearFree.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Clear.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* The continuation receives the empty header immediately. It may
     change the row again while dropping the detached elements, and need
     not return the header. The old array is freed after the last drop. *)
  Theorem wp_list_clear e api p base xs cap (R : iProp Σ) :
    clear_entries e api -∗ free_api (aligned_ticket token) MemDomain (cl_mem_free e) -∗
    list_header p base (length xs) cap -∗ list_slots token base xs cap -∗
    (list_header p NULL_loc 0 0 ={⊤}=∗ clear_drops e (rev xs) R) -∗
    WP call_ptr api p {{ _, R }}.
  Proof.
    iIntros "(Hcall & Himpl & Hset & Hsize & Hfree) Hmem (Hn & Hcap & Hitems) Hslots Hnext".
    iApply (wp_list_clear_call with "Hcall"). iApply (wp_clear_frame with "Himpl").
    iIntros (f Ha) "Ha Hb Hi Hit Hq".
    iApply (wps_clear_enter _ _ _ _ _ Ha with "Ha Hitems Hit").
    iIntros "Ha Hitems Hit". iDestruct "Hslots" as (old Hcontents) "Hblock".
    destruct old as [data|].
    - iDestruct "Hblock" as "[Htoken Hdata]".
      iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hdata") as "#B".
      iApply (wp_test_nonnull with "B"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      clear_jump.
      iApply (wps_clear_header e f p base (length xs) cap _ Ha ltac:(lia)
        with "Hsize Hset Ha [$Hn $Hcap $Hitems] Hi").
      iIntros "Ha Hheader Hi". iMod ("Hnext" with "Hheader") as "Hdrops".
      iApply (wps_clear_loop token e f base xs [] cap R
        with "Hit Hi [Htoken Hdata] Hdrops").
      { rewrite app_nil_r. iExists (Some data). by iFrame. }
      iIntros "Hit Hi Hslots HR".
      by iApply (wps_clear_free with "Hfree Hmem Ha Hb Hi Hit Hq Hslots HR").
    - destruct Hcontents as [_ [-> ->]]. iDestruct "Hblock" as %->.
      iApply (wp_is_null _ _ (val_to_of_loc NULL_loc)).
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. clear_jump.
      iMod ("Hnext" with "[$Hn $Hcap $Hitems]") as "HR".
      iApply wps_return. iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_word with "Hit") as "Hit". by iFrame.
  Qed.
End Clear.
