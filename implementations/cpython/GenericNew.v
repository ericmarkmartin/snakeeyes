From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import ObjectInit.
From SnakeEyes.Iris Require Import ObjectInit.
From SnakeEyes.CAPI Require Import Unary Indexed Ternary Stack Branch Memory ObjectInit.
From SnakeEyes.Examples.ObjectInit Require Import Code Proof.
From SnakeEyes.CPython Require Import Fields TruthOps GenericCode.

Local Open Scope string_scope.

Section Dispatch.
  Context `{!refinedcG Σ}.

  Definition alloc_field h slot := ptr_field h struct__typeobject "tp_alloc" slot.

  Lemma wp_generic_dispatch api h args kw slot (Φ : val -> iProp Σ) :
    fntbl_entry api impl_PyType_GenericNew -∗ alloc_field h slot -∗
    (∀ i, ⌜val_to_Z i i64 = Some 0⌝ -∗ alloc_field h slot -∗
        WP call_index slot h i {{ Φ }}) -∗
    WP call_three api h (val_of_loc args) kw {{ Φ }}.
  Proof.
    iIntros "Hfn Hslot Hnext".
    iApply (wp_call (val_of_loc api) [val_of_loc h; val_of_loc args; val_of_loc kw] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? endargs ? Hc Hend]; subst. inversion Hend; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ Φ v)%I).
      iSplitL; last by iIntros (v) "(Ha & Hb & Hc & Hv)"; iFrame.
      iApply wps_goto; [by rewrite lookup_fmap /=|iNext].
      rewrite /subst_stmt /subst_l /subst /=. wps_bind. iApply wp_call_bind.
      iPoseProof (read_local _ h Ha) as "#Hread".
      iPoseProof (read_field _ _ _ struct__typeobject "tp_alloc" slot
        ltac:(by eexists) with "Hread") as "#Hfield".
      iApply ("Hfield" with "[$Ha $Hslot]"). iIntros "[Ha Hslot]". simpl.
      iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply (wp_integer_cast _ _ 0); [done|done|]. iIntros (i Hi).
      iPoseProof ("Hnext" $! i with "[//] Hslot") as "Hcall".
      iApply (wp_wand with "Hcall"). iIntros (v) "Hv". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc". by iFrame.
  Qed.

  Context {W O E : Type}.
  Variable m : init_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable fresh : loc -> O -> O -> instance_layout -> option Z -> val -> iProp Σ.
  Local Notation post := (new_post c_target m runtime receiver NULL_loc fresh zero_byte owned).

  (* A custom tp_alloc may execute arbitrary callbacks. The original
     arguments stay opaque. The slot receives exactly the type and 0. *)
  Definition allocator_access : iProp Σ :=
    (□ ∀ h cls w l, ⌜layout_at m w cls l ∧ generic_fits c_target l 0⌝ -∗
       receiver h cls -∗ runtime w None -∗
       ∃ slot, alloc_field h slot ∗
        (∀ i, ⌜val_to_Z i i64 = Some 0⌝ -∗ alloc_field h slot -∗
          WP call_index slot h i {{ v, ∃ p, ⌜val_to_loc v = Some p⌝ ∗ post h cls w l p }}))%I.

  Theorem wp_PyType_GenericNew api :
    fntbl_entry api impl_PyType_GenericNew -∗ allocator_access -∗
    new_api m runtime receiver fresh owned api.
  Proof.
    iIntros "#Hfn #Haccess !>" (h args kw cls w l Hok) "Hh Hw".
    iDestruct ("Haccess" $! h cls w l with "[//] Hh Hw") as (slot) "[Hslot Hnext]".
    by iApply (wp_generic_dispatch with "Hfn Hslot Hnext").
  Qed.

  Definition default_slot slot : iProp Σ :=
    (□ ∀ h cls w l, ⌜layout_at m w cls l⌝ -∗ receiver h cls -∗ runtime w None -∗
      ⌜default_allocator m w cls = true⌝ ∗ alloc_field h slot ∗
      (alloc_field h slot -∗ receiver h cls ∗ runtime w None))%I.

  Lemma default_access slot :
    default_slot slot -∗ alloc_api m runtime receiver fresh slot -∗ allocator_access.
  Proof.
    iIntros "#Htype #Halloc !>" (h cls w l [Hl Hfit]) "Hh Hw".
    iDestruct ("Htype" $! h cls w l with "[//] Hh Hw") as "(%Hdefault & Hslot & Hback)".
    iExists slot. iFrame "Hslot". iIntros (i Hi) "Hslot".
    iDestruct ("Hback" with "Hslot") as "[Hh Hw]".
    rewrite /new_post Hdefault.
    iApply ("Halloc" $! h i cls w l 0 with "[//] [] Hh Hw"). done.
  Qed.

  Theorem wp_generic_new_client client api :
    fntbl_entry client (impl_client_generic_new api) -∗
    fntbl_entry api impl_PyType_GenericNew -∗ allocator_access -∗
    new_api m runtime receiver fresh owned client.
  Proof.
    iIntros "Hclient Hapi Halloc". iApply (wp_generic_new with "Hclient").
    by iApply (wp_PyType_GenericNew with "Hapi Halloc").
  Qed.

  Theorem wp_default_new_client client api slot :
    fntbl_entry client (impl_client_generic_new api) -∗
    fntbl_entry api impl_PyType_GenericNew -∗ default_slot slot -∗
    alloc_api m runtime receiver fresh slot -∗
    new_api m runtime receiver fresh owned client.
  Proof.
    iIntros "Hclient Hapi Hslot Halloc".
    iApply (wp_generic_new_client with "Hclient Hapi").
    by iApply (default_access with "Hslot Halloc").
  Qed.
End Dispatch.
