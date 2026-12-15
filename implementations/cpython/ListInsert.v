From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory.
From SnakeEyes.CAPI Require Import Memory Ternary Stack Branch.
From SnakeEyes.CPython Require Import Fields Probe SizeDispatch SequenceCheck
  MemoryGC ListTake ListResizeFrame ListSlots ListReallocApi ListInsertCode
  ListInsertFrame ListIns.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Insert.
  Context `{!refinedcG Σ}.

  Definition insert_entries env e ins api : iProp Σ :=
    (fntbl_entry api (insert_body env ins) ∗
     fntbl_entry (append_type env) impl_Py_TYPE ∗
     fntbl_entry (append_feature env) impl_PyType_HasFeature ∗
     ins_entries env e ins)%I.

  Lemma wp_PyList_Insert_valid env ins api p t flags iv j q (Φ : val -> iProp Σ) :
    val_to_Z iv i64 = Some j -> feature flags (1 ≪ 25) = true ->
    fntbl_entry api (insert_body env ins) -∗
    fntbl_entry (append_type env) impl_Py_TYPE -∗
    fntbl_entry (append_feature env) impl_PyType_HasFeature -∗
    object_type p t -∗ type_flags t flags -∗
    WP call_three ins p iv q {{ v, ⌜is_Some (val_to_Z v i32)⌝ ∗ Φ v }} -∗
    WP call_three api p iv q {{ v, object_type p t ∗ type_flags t flags ∗ Φ v }}.
  Proof.
    iIntros (Hiv Hflag) "#Hfn #Htype #Hfeat Hp Hflags Hinsert".
    iApply (wp_call (val_of_loc api) [val_of_loc p; iv; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hiv).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|s [|r [|? ?]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? last ? Hc Hend]; subst. inversion Hend; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "(Hs & Hr & _)".
      iExists (λ v, (a ↦|void*| ∗ b ↦|it_layout i64| ∗ c ↦|void*| ∗ s ↦|void*| ∗
        r ↦|it_layout i32| ∗ object_type p t ∗ type_flags t flags ∗ Φ v)%I).
      iSplitL; last first.
      { iIntros (v) "(Ha & Hb & Hc & Hs & Hr & Hp & Hflags & HΦ)". by iFrame. }
      iPoseProof (read_receiver_type _ a p t Ha with "Htype") as "#Hget".
      iPoseProof (read_feature_bit _ _ _ t flags 25 ltac:(done) ltac:(done) ltac:(done)
        with "Hfeat Hget") as "#Hread".
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      wps_bind. iApply wp_right_operand.
      iApply ("Hread" with "[$Ha $Hp $Hflags]"). iIntros (v Hv) "((Ha & Hp) & Hflags)".
      rewrite Hflag in Hv. iApply (wp_int_eq _ _ _ 0 1); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      iApply wps_goto; first done. iNext. rewrite /subst_stmt /subst_l /subst /=.
      iPoseProof (read_local a p Ha) as "#Hself".
      iPoseProof (read_cast with "Hself") as "#Harg".
      wps_bind. iApply ("Harg" with "Ha"). iIntros "Ha".
      iApply (wps_store _ _ _ PtrOp with "Hs"); first apply val_of_loc_n_length.
      iIntros (Hs) "Hs". wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local _ _ _ Hs with "Hs"). iIntros "Hs".
      iApply (wp_int_local _ _ _ _ _ Hb Hiv with "Hb"). iIntros "Hb".
      iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply (wp_wand with "Hinsert"). iIntros (u) "[%Hu HΦ]". destruct Hu as [z Hu].
      iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first exact (val_to_Z_length _ _ _ Hu).
      iIntros (Hr) "Hr". wps_bind.
      iApply (wp_int_local _ _ _ _ _ Hr Hu with "Hr"). iIntros "Hr". iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_int _ _ _ _ Hb Hiv with "Hb") as "Hb".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
      iPoseProof (forget_int _ _ _ _ Hr Hu with "Hr") as "Hr". by iFrame.
  Qed.

  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Theorem wp_PyList_Insert_allocated env e ins api p t flags q base xs n cap iv j P Q R S :
    val_to_Z iv i64 = Some j -> feature flags (1 ≪ 25) = true ->
    n = Z.of_nat (length xs) -> 0 < n+1 ≤ max_int i64 ->
    insert_entries env e ins api -∗
    realloc_api (aligned_ticket token) MemDomain (resize_realloc e) -∗
    object_type p t -∗ type_flags t flags -∗ insert_reference q P Q -∗
    list_header p base n cap -∗ list_slots token base xs cap -∗ (resize_report e R ∧ S) -∗
    WP call_three api p iv q {{ v, object_type p t ∗ type_flags t flags ∗
      ins_result token p q base xs n cap j (P ∗ R) (Q ∗ S) v }}.
  Proof.
    iIntros (Hiv Hflag Hn Hx) "(#Hfn & #Htype & #Hfeat & #Hins) #Hmem Hp Hflags Href
      Hheader Hslots Hcase".
    iDestruct (list_slots_fit with "Hslots") as %Hcap.
    iPoseProof (resize_step_from_memory _ _ _ _ _ _ _ _ Hn Hx
      with "Hmem Hslots Hcase") as "Hrequest".
    iApply (wp_PyList_Insert_valid _ _ _ _ _ _ _ _ _ _ Hiv Hflag
      with "Hfn Htype Hfeat Hp Hflags").
    iPoseProof (wp_ins1 token env e ins p q base xs n cap iv j P Q R S Hiv Hn Hx ltac:(lia)
      with "Hins Href Hheader Hrequest") as "Hcall".
    iApply (wp_wand with "Hcall"). iIntros (v) "Hresult". iSplit; last done.
    iDestruct "Hresult" as "[[-> _]|[-> _]]"; iPureIntro; [by exists (-1)|by exists 0].
  Qed.
End Insert.
