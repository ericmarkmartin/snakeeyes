From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory ObjectInit.
From SnakeEyes.Iris Require Import ObjectInit.
From SnakeEyes.CAPI Require Import Memory ObjectInit.
From SnakeEyes.CPython Require Import Increment GCReference GCHeader MemoryGC
  InitFrame InitVar InitWrapper InitStorage.

Local Open Scope Z_scope.

Section Bindings.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable m : init_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.
  Variable fresh : loc -> O -> O -> instance_layout -> option Z -> val -> iProp Σ.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  (* An actual class reference is incremented by the implementation.
     The binding supplies graph installation after all writes finish. *)
  Definition init_access d : iProp Σ :=
    (□ ∀ h cls w l n, ⌜layout_at m w cls l ∧ raw_ok m w cls ∧ plain_fits c_target l n⌝ -∗
       receiver h cls -∗ runtime w None -∗
       ∃ refs, low_count h refs ∗ tracer_disabled (runtime_global (header_code d)) ∗
        (∀ p data, low_count h (incremented refs) -∗
          tracer_disabled (runtime_global (header_code d)) -∗
          written_header p h n -∗ instance_bytes token p n data -∗
          |={⊤}=> receiver h cls ∗ ∃ x after,
            ⌜installed m cls n w x after⌝ ∗ fresh p x cls l n data ∗ runtime after None))%I.

  Definition init_failure d : iProp Σ :=
    (□ ∀ w, runtime w None -∗
      WP Call (Val (report_oom d)) [] {{ r, ⌜val_to_loc r = Some NULL_loc⌝ ∗
        ∃ ex after, ⌜no_memory m w ex after⌝ ∗ runtime after (Some ex) }})%I.

  Lemma wp_init_common d api v p h i cls w l old :
    val_to_loc v = Some p -> has_count i ->
    layout_at m w cls l ∧ raw_ok m w cls ∧ plain_fits c_target l (item_count i) ->
    fntbl_entry api (init_body d i) -∗ init_entries d i -∗ init_access d -∗ init_failure d -∗
    receiver h cls -∗
    storage NULL_loc (owned_block (aligned_ticket token)) p l (item_count i) old -∗
    runtime w None -∗
    WP init_call api v h i {{ r, ∃ q, ⌜val_to_loc r = Some q⌝ ∗
      init_post c_target m runtime receiver NULL_loc fresh h cls w p l (item_count i) old q }}.
  Proof.
    iIntros (Hv Hi Hok) "Hfn Hentries #Hclass #Hfail Hh Hstorage Hw".
    set Q := init_post c_target m runtime receiver NULL_loc fresh h cls w p l (item_count i) old p.
    iPoseProof (wp_public_init d api v p h i Q Hv Hi with "Hfn [-]") as "Hcall"; last first.
    { iApply (wp_wand with "Hcall"). iIntros (r) "H". iExists p. iExact "H". }
    rewrite /Q /init_post /storage /init_request. destruct old as [data|].
    - iDestruct "Hstorage" as "[%Hstorage Hblock]". destruct Hstorage as [Hnz Hlen].
      rewrite decide_False; last done.
      iDestruct (open_instance _ _ _ _ (extent_minimum _ _ _ (proj2 (proj2 Hok)) Hlen)
        with "Hblock") as "[Hblank Hbytes]".
      iSplit.
      { iDestruct "Hblank" as "([#Hb _] & _)". iApply (loc_in_bounds_shorten with "Hb"). lia. }
      iDestruct ("Hclass" $! h cls w l (item_count i) with "[] Hh Hw")
        as (refs) "(Hcount & Htrace & Hinstall)"; first done.
      iPoseProof (wp_init_worker _ _ _ _ _ Hi with "Hentries Hblank Hcount Htrace") as "Hcall".
      iApply wp_fupd. iApply (wp_wand with "Hcall"). iIntros (u) "(Hheader & Hcount & Htrace)".
      iMod ("Hinstall" with "Hcount Htrace Hheader Hbytes") as "[Hh H]".
      iDestruct "H" as (x after Hstep) "[Hfresh Hw]". iModIntro.
      iFrame "Hh". iSplit; first done. iExists x, after. by iFrame.
    - iDestruct "Hstorage" as %->. rewrite decide_True; last done.
      iApply (wp_wand with "(Hfail Hw)"). iIntros (r) "[$ H]".
      iDestruct "H" as (ex after Hoom) "Hw". iFrame "Hh".
      iSplit; first done. iExists ex, after. by iFrame.
  Qed.

  Theorem wp_PyObject_Init d api :
    fntbl_entry api (init_body d None) -∗ init_entries d None -∗
    init_access d -∗ init_failure d -∗
    init_api m runtime receiver fresh (aligned_ticket token) api.
  Proof.
    iIntros "#Hfn #Hentries #Hclass #Hfail !>" (v h i p cls w l n old Hv Hi Hok)
      "Hh Hstorage Hw".
    change (n = None) in Hi. subst n.
    by iApply (wp_init_common _ _ _ _ _ None _ _ _ _ Hv ltac:(done) Hok
      with "Hfn Hentries Hclass Hfail Hh Hstorage Hw").
  Qed.

  Definition variable_entries d : iProp Σ :=
    (initialize_entries (header_code d) (init_fixed d) ∗
     fntbl_entry (init_variable d) (InitCode.impl__PyObject_InitVar (set_size d) (init_fixed d)) ∗
     fntbl_entry (set_size d) InitCode.impl_Py_SET_SIZE)%I.

  Theorem wp_PyObject_InitVar d api :
    fntbl_entry api (InitCode.impl_PyObject_InitVar (report_oom d) (init_variable d)) -∗
    variable_entries d -∗ init_access d -∗ init_failure d -∗
    init_var_api m runtime receiver fresh (aligned_ticket token) api.
  Proof.
    iIntros "#Hfn [#Hinit #Hvar] #Hclass #Hfail !>" (v h i p cls w l n old Hv Hi Hok)
      "Hh Hstorage Hw".
    destruct Hi as [k [Hi ->]].
    by iApply (wp_init_common d api _ _ _ (Some (i,k)) _ _ _ _ Hv Hi Hok
      with "Hfn [$Hinit $Hvar] Hclass Hfail Hh Hstorage Hw").
  Qed.
End Bindings.
