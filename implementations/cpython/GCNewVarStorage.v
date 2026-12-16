From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TypeInfo ObjectInit.
From SnakeEyes.CAPI Require Import Unary Indexed Stack.
From SnakeEyes.CPython Require Import Fields BufferMethods Increment ReferenceCounts
  GCReference GCHeader GCType GCPreHeader GCNewCode GCNewFrame GCNew InitFrame InitVar
  GenericCode GenericSize ListNewObject GCNewVar.

Local Open Scope Z_scope.

(* The public generic allocator passes n+1 to the extent helper.
   The variable GC allocator uses n itself, including zero. *)
Definition variable_fits l n :=
  0 ≤ n ∧ 0 ≤ basicsize l ∧ itemsize l ∈ u64 ∧ extent l n ≤ max_int i64.

Lemma variable_extent_bounds l n :
  n ∈ i64 -> variable_fits l n ->
  n ∈ u64 ∧ basicsize l ∈ u64 ∧ n * itemsize l ∈ u64 ∧ 0 ≤ extent l n ≤ max_int i64.
Proof.
  intros Hn (Hpos & Hb & Hi & He).
  change (-2^63 ≤ n ≤ 2^63-1) in Hn. change (0 ≤ itemsize l ≤ 2^64-1) in Hi.
  change (extent l n ≤ 2^63-1) in He.
  change (0 ≤ n ≤ 2^64-1 ∧ 0 ≤ basicsize l ≤ 2^64-1 ∧
    0 ≤ n * itemsize l ≤ 2^64-1 ∧ 0 ≤ extent l n ≤ 2^63-1).
  rewrite /extent in He |- *. nia.
Qed.

Section Storage.
  Context `{!refinedcG Σ}.
  Implicit Types (t : loc) (R : loc -> iProp Σ) (F : iProp Σ).

  Definition variable_entries e api iv n :=
    (fntbl_entry api (gc_variable_body e) ∗
     fntbl_entry (prefix_size (gv_gc e)) (impl__PyType_PreHeaderSize (test_feature (gv_gc e))) ∗
     fntbl_entry (test_feature (gv_gc e)) GCNewCode.impl__PyType_HasFeature ∗
     fntbl_entry (gv_extent e) impl__PyObject_VAR_SIZE ∗
     init_entries (gv_init e) (Some (iv, n)))%I.

  Definition variable_type e t flags l :=
    (collector_flags t flags ∗ instance_extent t l ∗ low_count t (max_int u32) ∗
      tracer_disabled (runtime_global (header_code (gv_init e))))%I.

  Definition variable_result e t flags l n R F v :=
    (variable_type e t flags l ∗ list_allocation F
      (λ p, written_header p t (Some n) ∗ R p) v)%I.

  Theorem wp__PyObject_GC_NewVar e api t iv n flags l R F :
    val_to_Z iv i64 = Some n -> variable_fits l n -> plain_gc_flags flags ->
    variable_entries e api iv n -∗ variable_type e t flags l -∗
    gc_allocator (gv_gc e) t (padded 8 (extent l n)) (λ p, size_space p ∗ R p)%I F -∗
    WP call_index api t iv {{ variable_result e t flags l n R F }}.
  Proof.
    iIntros (Hi Hfits Hflags) "(Hapi & Hprefix & Htest & Hsize & Hinit)
      (Hflags & Hextent & Hclass & Htrace) Halloc".
    destruct (variable_extent_bounds _ _ (val_to_Z_in_range _ _ _ Hi) Hfits)
      as (Hitems & Hb & Hproduct & He).
    destruct Hfits as (Hnonnegative & _ & Hi0 & _).
    iApply (wp_gc_variable _ _ _ _ _ _ Hi with "Hapi").
    rewrite /variable_request decide_False; last lia.
    iPoseProof (wp__PyType_PreHeaderSize with "Hprefix Htest Hflags") as "Hpre".
    iApply (wp_wand with "Hpre"). iIntros (pre) "[%Hpre Hflags]".
    rewrite (plain_preheader _ Hflags) in Hpre. iSplit; first by iPureIntro; eexists.
    iPoseProof (wp_variable_extent _ _ _ _ _ Hi Hitems Hb Hi0 Hproduct He
      with "Hsize Hextent") as "Hbody".
    iApply (wp_wand with "Hbody"). iIntros (size) "[%Hsize Hextent]".
    iSplit; first by iPureIntro; eexists.
    iSpecialize ("Halloc" $! size pre Hsize Hpre).
    iApply (wp_wand with "Halloc"). iIntros (v) "[[-> Hfail]|Hresult]".
    - iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      rewrite decide_True; last done. iSplitL "Hflags Hextent Hclass Htrace"; first by iFrame.
      iExists NULL_loc. iSplit; first done. iSplitR; first iApply wp_if_precond_null.
      by rewrite decide_True.
    - iDestruct "Hresult" as (p ->) "(%Hp & Htype & Hcount & Hlength & HR)".
      have Hne : p ≠ NULL_loc by intros Heq; apply Hp; rewrite Heq.
      iAssert (loc_in_bounds p 0) as "#Hbounds".
      { iDestruct "Htype" as "[#Hbounds _]". iApply (loc_in_bounds_shorten with "Hbounds"). lia. }
      iExists p. iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
      rewrite decide_False; last done.
      iPoseProof (wp_init_worker (gv_init e) p t (Some (iv,n)) _ Hi
        with "Hinit [$Htype $Hcount $Hlength] Hclass Htrace") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (r) "(Hheader & Hclass & Htrace)".
      iEval (rewrite (proj2 (saturation_sticky 0))) in "Hclass".
      iSplitL "Hflags Hextent Hclass Htrace"; first by iFrame.
      iExists p. iSplit; first done. iSplitR; first by iApply wp_if_precond_alloc.
      rewrite decide_False; last done. by iFrame.
  Qed.
End Storage.
