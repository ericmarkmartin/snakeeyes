From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects TypeInfo.
From SnakeEyes.CAPI Require Import CString Binding Observation TypeInfo Indexed Stack.
From SnakeEyes.CPython Require Import BufferRequest TypeSlotCode SlotTable SlotFrame SlotLookup.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Opaque cp_slot_offsets.

Lemma slot_test i :
  (1 <=? i) && (i <=? final_slot) = negb (slot_invalid i).
Proof.
  destruct (slot_invalid i) eqn:Heq.
  - apply not_true_is_false. rewrite andb_true_iff !Z.leb_le.
    intros H. apply slot_valid in H. congruence.
  - apply andb_true_iff. rewrite !Z.leb_le. by apply slot_valid.
Qed.

Section Slot.
  Context `{!refinedcG Σ}.

  Lemma wp_slot_at api table file bad h v i target (Φ : val -> iProp Σ) :
    val_to_Z v i32 = Some i -> 1 ≤ i ≤ final_slot ->
    fntbl_entry api (impl_PyType_GetSlot table file bad) -∗
    type_slot_table table -∗
    (∀ row, ⌜cp_slot_offsets !! Z.to_nat i = Some row⌝ -∗
      slot_path h row target ∗
      (∀ r, ⌜pointer_value r target⌝ -∗ slot_path h row target -∗
        type_slot_table table -∗ Φ r)) -∗
    WP call_index api h v {{ Φ }}.
  Proof.
    iIntros (Hv Hi) "Hfn Htable Hpath".
    iApply (wp_slot_frame _ _ _ _ _ _ _ _ Hv with "Hfn").
    iIntros (a b c d Ha Hb) "Ha Hb Hc Hd". rewrite (proj2 (slot_valid i) Hi).
    iDestruct (slot_table_lookup _ _ Hi with "Htable") as (row Hrow) "[Hrow Htable]".
    iDestruct ("Hpath" $! row with "[]") as "[Hpath Hnext]"; first done.
    iApply (wps_slot_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hv
      with "Ha Hb Hc Hd Hrow Hpath").
    iIntros (r Hr) "Hrow Hpath". by iApply ("Hnext" with "[] Hpath (Htable Hrow)").
  Qed.

  Context {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver : loc -> O -> iProp Σ.

  Definition slot_runtime table w err := (type_slot_table table ∗ runtime w err)%I.

  (* The representation need only expose the fields selected by this row.
     The table itself is fixed by the pinned CPython layout probe. *)
  Definition slot_access : iProp Σ :=
    (□ ∀ h cls w i row, ⌜usable model w cls⌝ -∗ ⌜1 ≤ i ≤ final_slot⌝ -∗
      ⌜cp_slot_offsets !! Z.to_nat i = Some row⌝ -∗
      receiver h cls -∗ runtime w None -∗
      slot_path h row (slots model w cls i) ∗
      (slot_path h row (slots model w cls i) -∗ receiver h cls ∗ runtime w None))%I.

  Definition slot_failure file (bad : loc) : iProp Σ :=
    (□ ∀ cls w, ⌜usable model w cls⌝ -∗ runtime w None -∗
      cstring file (abstract_bytes "Objects/typeobject.c") ∗
      (cstring file (abstract_bytes "Objects/typeobject.c") -∗
       WP Call (Val bad) [Val file; Val (i2v 4934 i32)]
       {{ _, ∃ e after, ⌜fail model InvalidSlot cls w e after⌝ ∗ runtime after (Some e) }}))%I.

  Lemma wp_PyType_GetSlot api table file bad :
    fntbl_entry api (impl_PyType_GetSlot table file bad) -∗
    slot_access -∗ slot_failure file bad -∗ slot_api model (slot_runtime table) receiver api.
  Proof.
    iIntros "#Hfn #Haccess #Hfailure !>" ([h v] [cls i] w Hcls) "[Hh %Hv] [Htable Hw]".
    change (usable model w cls) in Hcls. change (val_to_Z v i32 = Some i) in Hv.
    destruct (slot_invalid i) eqn:Hinvalid.
    - iApply (wp_slot_frame _ _ _ _ _ _ _ _ Hv with "Hfn").
      iIntros (a b c d Ha Hb) "Ha Hb Hc Hd". rewrite Hinvalid.
      slot_jump. iDestruct ("Hfailure" $! cls w with "[] Hw") as "[Hfile Hbad]"; first done.
      wps_bind. iApply (wp_wand with "(Hbad Hfile)"). iIntros (r) "Herror".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hv with "Hb") as "Hb".
      iFrame "Ha Hb Hc Hd". iSplitL "Hh"; first by iFrame.
      iDestruct "Herror" as (e after He) "Hw". iExists (Raised e), after.
      iSplit.
      { iPureIntro. rewrite /type_slot slot_test Hinvalid. by exists e. }
      iSplit; first by iPureIntro; apply val_to_of_loc. by iFrame.
    - have Hi := proj1 (slot_valid i) Hinvalid.
      iApply (wp_slot_at _ _ _ _ _ _ _ (slots model w cls i) _ Hv Hi with "Hfn Htable").
      iIntros (row Hrow).
      iDestruct ("Haccess" $! h cls w i row with "[] [] [] Hh Hw") as "[Hpath Hclose]"; try done.
      iFrame "Hpath". iIntros (r Hr) "Hpath Htable".
      iDestruct ("Hclose" with "Hpath") as "[Hh Hw]". iSplitL "Hh"; first by iFrame.
      iExists (Returned (slots model w cls i)), w. iSplit.
      { iPureIntro. by rewrite /type_slot slot_test Hinvalid. }
      by iFrame.
  Qed.
End Slot.
