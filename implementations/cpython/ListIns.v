From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed.
From SnakeEyes.CAPI Require Import Ssize Stack Unary Ternary IntBranch Branch.
From SnakeEyes.CPython Require Import Fields Payload ReferenceCode Increment
  ListTake ListCells ListSlots ListResizeFrame ListResizeCheck ListResize
  ListInsertFrame ListClip ListInsertCommit.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section InsertOne.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.
  Implicit Types (R S P Q : iProp Σ).

  Definition ins_entries env e ins : iProp Σ :=
    (fntbl_entry ins (ins_body env e) ∗ resize_entries env e ∗
     fntbl_entry (append_newref env) (impl__Py_NewRef (append_inc env)) ∗
     fntbl_entry (append_inc env) impl_Py_INCREF)%I.

  (* Insertion retains only after a successful resize. A failure
     therefore returns the exact original count, even at saturation. *)
  Definition insert_reference q P Q : iProp Σ :=
    (loc_in_bounds q 0 ∗ (P ∧ ∃ k, low_count q k ∗ (low_count q (incremented k) -∗ Q)))%I.

  Lemma insert_reference_count q k :
    low_count q k -∗ insert_reference q (low_count q k) (low_count q (incremented k)).
  Proof.
    iIntros "H". iSplit.
    { iDestruct "H" as "[#Hb _]". iApply (loc_in_bounds_shorten with "Hb"). lia. }
    iSplit; first done. iExists k. iFrame. by iIntros "$".
  Qed.

  Definition ins_result p q base xs n cap j R S v : iProp Σ :=
    ((⌜v = i2v (-1) i32⌝ ∗ list_header p base n cap ∗ list_slots token base xs cap ∗ R) ∨
     (⌜v = i2v 0 i32⌝ ∗ ∃ fresh, list_header p fresh (n+1) (inserted_capacity n cap) ∗
       list_slots token fresh (insert_at xs j q) (inserted_capacity n cap) ∗ S))%I.

  Theorem wp_ins1 env e ins p q base xs n cap iv j P Q R S :
    val_to_Z iv i64 = Some j -> n = Z.of_nat (length xs) ->
    0 < n+1 ≤ max_int i64 -> 0 ≤ cap ->
    ins_entries env e ins -∗ insert_reference q P Q -∗ list_header p base n cap -∗
    resize_step_request e base n cap (list_slots token base xs cap ∗ R)
      (λ fresh, list_slots token fresh xs (inserted_capacity n cap) ∗ S)%I -∗
    WP call_three ins p iv q {{ ins_result p q base xs n cap j (P ∗ R) (Q ∗ S) }}.
  Proof.
    iIntros (Hiv Hn Hx Hcap) "(#Hfn & #Hresize & #Hnew & #Hinc) [#Hq Href]
      (Hsize & Hcap & Hitems) Hrequest".
    iPoseProof "Hresize" as "(_ & _ & #Hget & _)".
    iApply (wp_ins_frame _ _ _ _ _ _ _ _ Hiv with "Hfn").
    iIntros (f Ha Hc) "Ha Hj Hc Hi Ht Hn".
    iPoseProof (read_list_size _ p n with "Hget") as "#Hlen".
    iPoseProof (read_size_call _ _ _ _ _ Ha with "Hlen") as "#Hcall".
    ins_jump. wps_bind. iApply ("Hcall" with "[$Ha $Hsize]"). iIntros (nv Hnv) "[Ha Hsize]".
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first exact (val_to_Z_length _ _ _ Hnv).
    iIntros (Hl) "Hn". wps_bind. iApply wp_left_operand.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_test_nonnull with "Hq"). iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    ins_jump. ins_jump. wps_bind. iApply wp_left_operand.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    have Hinc : n + 1 ∈ i64.
    { change (0 < n + 1 ≤ 2^63-1) in Hx. change (-2^63 ≤ n + 1 ≤ 2^63-1). lia. }
    iApply (wp_append_length _ _ _ _ Hl Hnv Hinc with "Hn"). iIntros (v Hv) "Hn".
    iPoseProof (wp_list_resize_step _ _ _ _ _ _ _ _ _ Hv Hx Hcap
      with "Hresize [$Hsize $Hcap $Hitems] Hrequest") as "Hstep".
    iApply (wp_wand with "Hstep"). iIntros (r) "Hresult".
    iDestruct "Hresult" as "[(-> & Hheader & Hslots & HR)|[-> Hfresh]]".
    - iDestruct "Href" as "[HP _]".
      iApply (wp_int_lt _ _ _ (-1) 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. ins_jump. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext. iApply wps_return.
      iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
      iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
      iPoseProof (number_layout with "Hj") as "Hj".
      iPoseProof (forget_int _ _ _ _ Hl Hnv with "Hn") as "Hn".
      rewrite /ins_post. iFrame "Ha Hj Hc Hi Ht Hn". iLeft. by iFrame.
    - iDestruct "Href" as "[_ Href]". iDestruct "Href" as (k) "[Hcount Hclose]".
      iDestruct "Hfresh" as (fresh) "((Hsize & Hcap & Hitems) & Hslots & HS)".
      iApply (wp_int_lt _ _ _ 0 0); [done|done|]. iNext.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. ins_jump.
      iApply (wps_clip_insert _ _ _ n j _ ltac:(lia) with "Hj [Hn]").
      { iExists nv. by iFrame. }
      iIntros "Hj Hn".
      iApply (wps_insert_commit _ _ _ _ _ _ _ _ _ _ _ j _ Ha Hc Hn ltac:(lia)
        (inserted_capacity_room n cap Hx)
        with "Hnew Hinc Hcount Hitems Hslots Ha Hj Hc Hi Ht Hn").
      iIntros "Hcount Hitems Hslots". iPoseProof ("Hclose" with "Hcount") as "HQ".
      iRight. iSplit; first done. iExists fresh. by iFrame.
  Qed.
End InsertOne.
