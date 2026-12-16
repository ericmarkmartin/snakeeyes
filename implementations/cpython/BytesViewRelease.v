From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Text.
From SnakeEyes.CAPI Require Import Unary StringBuffers.
From SnakeEyes.CPython Require Import MemoryGC ReferenceWrappers ReleaseCode SequenceCheck
  BytesNewFrame BytesNewRow ObjectRelease BytesRelease BytesViewFrame BytesViewGuard
  BytesViewRow BytesViewLoaded.
From SnakeEyes.Examples.StringBuffers Require Import Copy.

Local Open Scope Z_scope.

Section Drop.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Definition bytes_drop d r api :=
    (∃ xdec dec, fntbl_entry api (impl_Py_DecRef xdec) ∗
      fntbl_entry xdec (impl_Py_XDECREF dec) ∗
      release_services (aligned_ticket token) dec (bn_runtime d) r)%I.

  Theorem wp_drop_loaded d r api p bs :
    bytes_drop d r api -∗ release_fields (bn_runtime d) r (bn_type d) -∗
    bytes_loaded token d p bs -∗
    WP call_ptr api p {{ _, release_fields (bn_runtime d) r (bn_type d) }}.
  Proof.
    iIntros "(%xdec & %dec & Hfn & Hxdec & Hservices) Hfields Hloaded".
    iPoseProof (bytes_forget_loaded with "Hloaded") as "Hprivate".
    iAssert (loc_in_bounds p 0) as "#Hb".
    { iDestruct "Hprivate" as "(((_ & #Hb & _) & _) & _)".
      iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iDestruct (loc_in_bounds_ptr_in_range with "Hb") as %[Hlo _].
    change (1 ≤ p.2) in Hlo. have Hnz : p ≠ NULL_loc by intros ->.
    iApply (wp_reference_void _ _ _ _ _ (val_to_of_loc p) with "Hfn").
    iApply (wp_nullable_reference _ _ _ _ _ (val_to_of_loc p) with "Hxdec []").
    { by iApply wp_if_precond_alloc. }
    rewrite decide_False; last done.
    by iApply (wp_release_private_bytes with "Hservices Hfields Hprivate").
  Qed.

  Definition bytes_counted e view :=
    (fntbl_entry view (bytes_status_body e) ∗ bytes_members e ∗ bytes_getters e)%I.

  Theorem wp_loaded_copy_view d r e view drop p flags bs (R : iProp Σ) :
    bytes_flag flags = true ->
    bytes_counted e view -∗ bytes_drop d r drop -∗
    type_flags (bn_type d) flags -∗ release_fields (bn_runtime d) r (bn_type d) -∗
    bytes_loaded token d p bs -∗
    (type_flags (bn_type d) flags -∗ release_fields (bn_runtime d) r (bn_type d) -∗ R) -∗
    copy_view view drop p (byte_val <$> bs) R.
  Proof.
    iIntros (Hflag) "(Hfn & Hmembers & Hgetters) Hdrop Hflags Hfields Hloaded Hnext".
    iIntros (s n old saved) "Hs Hn".
    iApply (wp_bytes_loaded_status token d e view p flags bs s n old (Some saved) _ Hflag
      with "Hfn Hmembers Hgetters [//] Hflags Hloaded Hs Hn").
    iIntros "Hflags Hs Hn Hloan". iSplit; first done.
    rewrite /character_count length_fmap. iFrame "Hn".
    iExists (p +ₗ 32), (val_of_loc (p +ₗ 32)). iFrame "Hs".
    iApply (read_loan_wand with "Hloan"). iIntros "Hloaded".
    iPoseProof (wp_drop_loaded with "Hdrop Hfields Hloaded") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hfields". by iApply ("Hnext" with "Hflags Hfields").
  Qed.
End Drop.
