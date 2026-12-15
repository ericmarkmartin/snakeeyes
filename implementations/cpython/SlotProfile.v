From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import TypeInfo.
From SnakeEyes.CAPI Require Import Indexed Binding TypeInfo.
From SnakeEyes.Examples.TypeInfo Require Import Code Proof.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch TypeSlotCode SlotTable SlotLookup TypeSlot.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Opaque cp_slot_offsets.

Section Profile.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : type_model W O loc E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable borrow : loc -> O -> iProp Σ.
  Variable layout : O -> Z -> option loc.

  Definition fixed_slot_runtime w err :=
    (⌜∀ cls i, slots model w cls i = layout cls i⌝ ∗ runtime w err)%I.

  (* Keep a fractional view of each legal slot. Several rows may share
     the same parent field. Row zero is the unused sentinel. *)
  Definition fixed_slot_receiver h cls :=
    (borrow h cls ∗ [∗ list] j ↦ row ∈ cp_slot_offsets,
      if decide (j = 0%nat) then emp else slot_path h row (layout cls (Z.of_nat j)))%I.

  Lemma fixed_slot_access :
    ⊢ slot_access model fixed_slot_runtime fixed_slot_receiver.
  Proof.
    iIntros "!>" (h cls w i row _ Hi Hrow) "[Hborrow Hfields] [%Hlayout Hw]".
    iDestruct (big_sepL_lookup_acc _ _ _ _ Hrow with "Hfields") as "[Hpath Hclose]".
    rewrite Hlayout. have Hnz : Z.to_nat i ≠ 0%nat by lia.
    iEval (rewrite decide_False; last done) in "Hpath".
    iEval (rewrite decide_False; last done) in "Hclose".
    iEval (rewrite Z2Nat.id; last lia) in "Hpath".
    iEval (rewrite Z2Nat.id; last lia) in "Hclose".
    iFrame "Hpath". iIntros "Hpath". iDestruct ("Hclose" with "Hpath") as "Hfields".
    rewrite /fixed_slot_receiver /fixed_slot_runtime. by iFrame.
  Qed.

  Theorem wp_slot_profile client api table file bad :
    fntbl_entry client (impl_client_type_slot api) -∗
    fntbl_entry api (impl_PyType_GetSlot table file bad) -∗
    slot_failure model fixed_slot_runtime file bad -∗
    slot_api model (slot_runtime fixed_slot_runtime table) fixed_slot_receiver client.
  Proof.
    iIntros "Hclient Hapi Hbad". iApply (wp_type_slot with "Hclient").
    iApply (wp_PyType_GetSlot with "Hapi [] Hbad"). iApply fixed_slot_access.
  Qed.
End Profile.

Local Transparent cp_slot_offsets.

(* Valid slot clients can also use individual fields from the dispatch
   proofs. They need neither a global profile nor the exception helper. *)
Definition length_slot k : Z := match k with SeqMethods => 45 | MapMethods => 4 end.
Definition length_row k : Z * Z :=
  match k with SeqMethods => (104, 0) | MapMethods => (112, 0) end.

Lemma length_offset k :
  cp_slot_offsets !! Z.to_nat (length_slot k) = Some (length_row k).
Proof. by destruct k. Qed.

Lemma slot_pointer target :
  (∀ a, target = Some a -> a ≠ 0) ->
  pointer_value (val_of_loc (pointer target)) (fn_loc <$> target).
Proof.
  intros H. destruct target as [a|]; rewrite /pointer_value /pointer /= val_to_of_loc; firstorder.
Qed.

Section Methods.
  Context `{!refinedcG Σ}.

  Lemma share_slot_word t sl name p offset :
    (t at{sl}ₗ name) = (t +ₗ offset) ->
    ptr_field t sl name p -∗ ptr_field t sl name p ∗ slot_word t offset p.
  Proof.
    iIntros (Heq) "(#Hb & %Hlayout & Hf)". iDestruct "Hf" as (q) "[H1 H2]".
    rewrite /ptr_field /slot_word -Heq. iSplitL "H1".
    - iFrame "Hb". iSplit; first done. by iExists (q/2)%Qp.
    - iSplit; first done. by iExists (q/2)%Qp.
  Qed.

  Lemma length_path k t m target :
    (∀ a, target = Some a -> a ≠ 0) ->
    methods k t m -∗ method k m target -∗
    methods k t m ∗ method k m target ∗ slot_path t (length_row k) (fn_loc <$> target).
  Proof.
    iIntros (Hnz) "Hm Hfn".
    iDestruct (share_slot_word t SizeCode.struct__typeobject (table_name k) m
      (length_row k).1 ltac:(by destruct k) with "Hm")
      as "[Hm Hparent]". iFrame "Hm".
    iDestruct "Hfn" as "[%Hnull|Hfn]".
    - destruct Hnull as [-> ->]. iSplitR; first by iLeft.
      iExists NULL_loc. iFrame. iSplitR; first by iModIntro; iApply wp_if_precond_null.
      by rewrite /slot_tail decide_True.
    - iDestruct (field_bounds with "Hfn") as "#Hb".
      iDestruct (loc_in_bounds_has_alloc_id with "Hb") as %[id Hid].
      have Hm : m ≠ NULL_loc by intros ->.
      iDestruct (share_slot_word m (table_layout k) (length_name k) (pointer target)
        (length_row k).2 ltac:(by destruct k) with "Hfn")
        as "[Hfn Hword]".
      iSplitL "Hfn"; first by iRight. iExists m. iFrame.
      iSplitR; first by iModIntro; iApply wp_if_precond_alloc.
      rewrite /slot_tail decide_False; last done. rewrite decide_False; last by destruct k.
      iExists (pointer target). iFrame. iPureIntro. by apply slot_pointer.
  Qed.

  Lemma wp_known_slot client api table file bad h v i row target :
    val_to_Z v i32 = Some i -> 1 ≤ i ≤ final_slot ->
    cp_slot_offsets !! Z.to_nat i = Some row ->
    fntbl_entry client (impl_client_type_slot api) -∗
    fntbl_entry api (impl_PyType_GetSlot table file bad) -∗
    type_slot_table table -∗ slot_path h row target -∗
    WP call_index client h v {{ r, ⌜pointer_value r target⌝ ∗
      type_slot_table table ∗ slot_path h row target }}.
  Proof.
    iIntros (Hv Hi Hrow) "Hclient Hapi Htable Hpath".
    iApply (wp_forward_int i32 _ _ _ _ i _ Hv with "Hclient").
    iApply (wp_slot_at _ _ _ _ _ _ _ target _ Hv Hi with "Hapi Htable").
    iIntros (row' Hrow'). rewrite Hrow in Hrow'. injection Hrow' as <-.
    iFrame "Hpath". iIntros (r Hr) "Hpath Htable". by iFrame.
  Qed.

  Theorem wp_length_slot client api table file bad k t m target v :
    val_to_Z v i32 = Some (length_slot k) -> (∀ a, target = Some a -> a ≠ 0) ->
    fntbl_entry client (impl_client_type_slot api) -∗
    fntbl_entry api (impl_PyType_GetSlot table file bad) -∗
    type_slot_table table -∗ methods k t m -∗ method k m target -∗
    WP call_index client t v {{ r, ⌜pointer_value r (fn_loc <$> target)⌝ ∗
      type_slot_table table ∗ methods k t m ∗ method k m target }}.
  Proof.
    iIntros (Hv Hnz) "Hclient Hapi Htable Hm Hfn".
    iDestruct (length_path _ _ _ _ Hnz with "Hm Hfn") as "(Hm & Hfn & Hpath)".
    have Hi : 1 ≤ length_slot k ≤ final_slot by destruct k.
    iPoseProof (wp_known_slot _ _ _ _ _ _ _ _ _ _ Hv Hi (length_offset k) with
      "Hclient Hapi Htable Hpath") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (r) "[%Hr [Htable _]]". iSplit; first done. iFrame "Htable Hm Hfn".
  Qed.

  Theorem wp_call_slot client api table file bad t target v :
    val_to_Z v i32 = Some 50 -> (∀ a, target = Some a -> a ≠ 0) ->
    fntbl_entry client (impl_client_type_slot api) -∗
    fntbl_entry api (impl_PyType_GetSlot table file bad) -∗
    type_slot_table table -∗ ptr_field t TruthCode.struct__typeobject "tp_call" (pointer target) -∗
    WP call_index client t v {{ r, ⌜pointer_value r (fn_loc <$> target)⌝ ∗
      type_slot_table table ∗ ptr_field t TruthCode.struct__typeobject "tp_call" (pointer target) }}.
  Proof.
    iIntros (Hv Hnz) "Hclient Hapi Htable Hfn".
    iDestruct (share_slot_word t TruthCode.struct__typeobject "tp_call" _ 128 eq_refl with "Hfn")
      as "[Hfn Hword]".
    iAssert (slot_path t (128, -1) (fn_loc <$> target)) with "[Hword]" as "Hpath".
    { iExists (pointer target). iFrame. iSplitR.
      - iModIntro. destruct target as [a|]; first by rewrite /wp_if_precond /pointer /fn_loc.
        iApply wp_if_precond_null.
      - destruct target as [a|].
        + rewrite /slot_tail decide_False; last by discriminate.
          iPureIntro. exact (slot_pointer _ Hnz).
        + by rewrite /slot_tail decide_True. }
    iPoseProof (wp_known_slot _ _ _ _ _ _ _ _ (128,-1) _ Hv ltac:(done) eq_refl with
      "Hclient Hapi Htable Hpath") as "Hcall".
    iApply (wp_wand with "Hcall").
    iIntros (r) "[%Hr [Htable _]]". iSplit; first done. iFrame "Htable Hfn".
  Qed.
End Methods.
