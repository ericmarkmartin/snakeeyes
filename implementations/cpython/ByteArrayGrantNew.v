From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Unary ObjectInit.
From SnakeEyes.CPython Require Import GCType GCHeader GCReference Increment InitFrame
  InitVar InitWrapper ObjectNewBody ObjectNew ByteArrayExports ByteArrayNewFrame
  ByteArrayNewStorage ByteArrayNewHeader ByteArrayNewResults ByteArrayDropBlocks
  ByteArrayGrant ByteArrayGrantApi.

Local Open Scope Z_scope.

Section New.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition granted_array e p :=
    (array_owned token e p ∗ array_unused p ∗
       (p +ₗ 32) ↦|void*| ∗ array_exports p 0)%I.

  Definition array_grant_paths e (Q : loc -> iProp Σ) :=
    (array_report e (Q NULL_loc) ∧
      ∃ refs, low_count (an_type e) refs ∗ tracer_disabled (array_rt e) ∗
        ∀ p, ⌜p ≠ NULL_loc⌝ -∗ granted_array e p -∗
        low_count (an_type e) (incremented refs) -∗ tracer_disabled (array_rt e) -∗ Q p)%I.

  (* Carry the allocator's last signed word across _PyObject_Init.
     The general-purpose object constructor deliberately hides it
     inside an untyped byte block. *)
  Theorem wp_granted_object e Q :
    fixed_new_entries (an_object e) (an_new e) -∗
    array_grant_api token (on_malloc (an_object e)) -∗ basic_size (an_type e) 56 -∗
    (basic_size (an_type e) 56 -∗ array_grant_paths e Q) -∗
    WP call_ptr (an_new e) (an_type e) {{ object_new_post Q }}.
  Proof.
    iIntros "(Hfn & Hsize & Hinit) #Hmalloc Hfield Hnext".
    iApply (wp_fixed_request with "Hfn").
    iPoseProof (wp__PyObject_SIZE _ _ 56 ltac:(done) with "Hsize Hfield") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "[%Hv Hfield]".
    iSpecialize ("Hnext" with "Hfield"). iSplit; first by iPureIntro; eexists.
    iApply (wp_wand with "(Hmalloc [//])").
    iIntros (r) "(%p & %Hr & [->|Halloc])".
    - iExists NULL_loc. iSplit; first done.
      rewrite /init_request decide_True; last done. by iDestruct "Hnext" as "[$ _]".
    - iDestruct "Halloc" as (raw [Hp [Hlen Hzero]]) "Hraw".
      iDestruct (open_array_grant _ _ _ Hlen Hzero with "Hraw") as
        "(%Halign & Hticket & Hblank & Hunused & Hdata & Hexports)".
      iDestruct "Hnext" as "[_ (%refs & Hrefs & Htrace & Hnext)]".
      iExists p. iSplit; first done. rewrite /init_request decide_False; last done.
      iSplit.
      { iDestruct "Hexports" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iPoseProof (wp_init_worker _ _ _ None _ ltac:(done)
        with "Hinit Hblank Hrefs Htrace") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (u) "[(Htype & Hlo & Hhi & _) Hrest]".
      iDestruct "Hrest" as "[Hrefs Htrace]".
      iApply ("Hnext" with "[//] [-Hrefs Htrace] Hrefs Htrace"). by iFrame.
  Qed.
End New.
