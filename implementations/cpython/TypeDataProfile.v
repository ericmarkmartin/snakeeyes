From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TypeInfo.
From SnakeEyes.CAPI Require Import Binary TypeInfo.
From SnakeEyes.Examples.TypeInfo Require Import Code Proof.
From SnakeEyes.CPython Require Import TypeDataCode TypeFields TypeData.

Section Profile.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : loc -> O -> iProp Σ.
  Variable layout : O -> option extension.
  Variable bytes : O -> nat.

  (* A fixed profile ties semantic extension declarations to the two
     measured sizes and covers the entire enclosing allocation. *)
  Definition extension_runtime w err : iProp Σ :=
    (⌜(∀ cls, reserved model w cls = layout cls) ∧
       (∀ x cls ext, extended_instance model w x cls ext ->
          (Z.to_nat (extended_size type_alignment ext) ≤ bytes x)%nat)⌝ ∗ runtime w err)%I.

  Definition extension_receiver p x : iProp Σ :=
    (borrow p x ∗ loc_in_bounds p (bytes x) ∗
     if layout x is Some ext then
       measured_base p (base_size ext) ∗ measured_size p (extended_size type_alignment ext)
     else emp)%I.

  Lemma fixed_extension_fields :
    ⊢ extension_fields model extension_runtime extension_receiver.
  Proof.
    iIntros "!>" (h cls ext w err [_ Hext]) "(Hh & #Hb & Hfields) [%Hok Hw]".
    rewrite (proj1 Hok cls) in Hext. iEval (rewrite Hext) in "Hfields".
    iDestruct "Hfields" as "[Hbase Hsize]". iFrame "Hbase Hsize".
    iIntros "Hbase Hsize". rewrite /extension_receiver Hext /extension_runtime.
    by iFrame "Hb ∗".
  Qed.

  Lemma fixed_extension_space :
    ⊢ extension_space model extension_runtime extension_receiver.
  Proof.
    iIntros "!>" (p x cls ext w err Hext) "(Hp & #Hb & Hfields) [%Hok Hw]".
    iSplitR; first by iApply (loc_in_bounds_shorten with "Hb"); apply (proj2 Hok x cls ext Hext).
    rewrite /extension_receiver /extension_runtime. by iFrame "Hb ∗".
  Qed.

  Theorem wp_size_profile client api align :
    fntbl_entry client (impl_client_type_data_size api) -∗
    fntbl_entry api (impl_PyType_GetTypeDataSize align) -∗ fntbl_entry align impl__align_up -∗
    size_api model extension_runtime extension_receiver client.
  Proof.
    iIntros "Hclient Hapi Halign".
    iApply (wp_data_size_client with "Hclient Hapi Halign []"). iApply fixed_extension_fields.
  Qed.

  (* The data call preserves any pending exception. The subsequent
     load consumes a separate byte permission and returns it intact. *)
  Theorem wp_initial_profile client api align p h x cls ext w err frac byte :
    extended_instance model w x cls ext ->
    fntbl_entry client (impl_client_data_initial api) -∗
    fntbl_entry api (impl_PyObject_GetTypeData align) -∗ fntbl_entry align impl__align_up -∗
    extension_receiver p x -∗ extension_receiver h cls -∗ extension_runtime w err -∗
    initial p ext frac byte -∗
    WP call_pair client p h {{ v, ⌜val_to_Z v u8 = Some (byte_val byte)⌝ ∗
      extension_receiver p x ∗ extension_receiver h cls ∗ extension_runtime w err ∗
      initial p ext frac byte }}.
  Proof.
    iIntros (Hext) "Hclient Hapi Halign Hp Hh Hw Hbyte".
    iApply (wp_data_initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hext with
      "Hclient [Hapi Halign] Hp Hh Hw Hbyte").
    iApply (wp_PyObject_GetTypeData with "Hapi Halign [] []").
    - iApply fixed_extension_fields.
    - iApply fixed_extension_space.
  Qed.
End Profile.
