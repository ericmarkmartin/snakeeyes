From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Branch Stack BufferLayout.
From SnakeEyes.CPython Require Import Fields Probe IndexBounds
  BufferVectors BufferColumns BufferFields BufferWalk.

Local Open Scope string_scope.

Definition scaled_offset a (b k : loc) :=
  BinOp MulOp (IntOp i64) (IntOp i64) (view_axis a "strides" k)
    (use{IntOp i64} (axis_offset (!{PtrOp} (Val b)) k))%E.

Definition byte_offset e amount :=
  (e at_offset{it_layout u8, PtrOp, IntOp i64} amount)%E.

Definition indirect_test a k :=
  LogicalAnd (IntOp i32) (IntOp i32) i32 (column_test true a "suboffsets")
    (BinOp (GeOp i32) (IntOp i64) (IntOp i64) (view_axis a "suboffsets" k)
      (UnOp (CastOp (IntOp i64)) (IntOp i32) (i2v 0 i32))).

Definition indirect_base (cur : loc) :=
  (use{PtrOp} (UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val cur))))%E.

Section Address.
  Context `{!refinedcG Σ}.

  Lemma wp_offset_amount e amount (Φ : val -> iProp Σ) :
    WP amount {{ v, WP byte_offset e (Val v) {{ Φ }} }} -∗ WP byte_offset e amount {{ Φ }}.
  Proof. iIntros "H". rewrite /byte_offset. wp_bind. done. Qed.

  Lemma wp_add_bytes p v delta (Φ : val -> iProp Σ) :
    val_to_Z v i64 = Some delta -> loc_in_bounds (p +ₗ delta) 0 -∗
    Φ (val_of_loc (p +ₗ delta)) -∗ WP byte_offset (Val p) (Val v) {{ Φ }}.
  Proof.
    iIntros (Hv) "#Hp HΦ".
    iApply (wp_ptr_offset _ _ p _ _ delta); [apply val_to_of_loc|done| |].
    - by rewrite offset_loc_sz1.
    - iNext. by rewrite offset_loc_sz1.
  Qed.

  Lemma wp_add_index R a b k cur p q kv i here s ss f x (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc b void* -> has_layout_loc k (it_layout i32) ->
    has_layout_loc cur void* -> val_to_Z kv i32 = Some i -> (s * x)%Z ∈ i64 ->
    loc_in_bounds p 80 -∗ loc_in_bounds (here +ₗ (s * x)%Z) 0 -∗
    column_loan R (p +ₗ 56) i 1 (Some (s :: ss)) -∗
    a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ k ↦ kv -∗ cur ↦ val_of_loc here -∗
    R -∗ axis_number f (axis_address q i) x -∗
    (a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ k ↦ kv -∗ cur ↦ val_of_loc here -∗
     R -∗ axis_number f (axis_address q i) x -∗ Φ (val_of_loc (here +ₗ (s * x)%Z))) -∗
    WP byte_offset (use{PtrOp} (Val cur))%E (scaled_offset a b k) {{ Φ }}.
  Proof.
    iIntros (Ha Hb Hk Hcur Hkv Hprod) "#Hp #Hnext #Hstrides Ha Hb Hk Hcur HR Hx HΦ".
    iApply wp_offset_amount. iApply wp_left_operand.
    iApply (wp_view_axis _ _ _ "strides" _ _ _ _ _ _ _ ltac:(by eexists) Ha Hk Hkv
      with "Hp Hstrides Ha Hk HR").
    iIntros (u Hu) "Ha Hk HR". iApply wp_right_operand.
    iPoseProof (read_local b q Hb) as "#Hread".
    iApply (wp_axis_read _ _ _ _ _ _ _ _ _ Hk Hkv with "Hread Hk Hb Hx").
    iIntros (v Hv) "Hk Hb Hx".
    iApply (wp_int_arithop _ _ _ _ s x (s * x)); [done|done|done|done|].
    iIntros (r Hr). iNext. rewrite /byte_offset. wp_bind.
    iApply (wp_ptr_local _ _ _ Hcur with "Hcur"). iIntros "Hcur".
    iApply (wp_add_bytes _ _ _ _ (val_to_of_Z _ _ _ _ Hr) with "Hnext").
    by iApply ("HΦ" with "Ha Hb Hk Hcur HR Hx").
  Qed.

  Lemma read_indirect_test R a p k kv i subs :
    has_layout_loc a void* -> has_layout_loc k (it_layout i32) ->
    val_to_Z kv i32 = Some i -> subs <> Some [] ->
    loc_in_bounds p 80 -∗ column_loan R (p +ₗ 64) i 1 subs -∗
    reads_flag (a ↦ val_of_loc p ∗ k ↦ kv ∗ R) (indirect_test a k)
      (negb (Z.ltb (sub_head subs) 0)).
  Proof.
    iIntros (Ha Hk Hkv Hsubs) "#Hp #Hcolumn".
    have Hflag : negb (Z.ltb (sub_head subs) 0) =
        (present subs && bool_decide (sub_head subs >= 0))%bool.
    { destruct subs; last done. simpl present.
      destruct (Z.ltb (sub_head (Some l)) 0) eqn:Hlt; case_bool_decide; try done.
      - apply Z.ltb_lt in Hlt. lia.
      - apply Z.ltb_ge in Hlt. lia. }
    rewrite Hflag. iApply flag_and.
    - iPoseProof (read_column_test true R a p "suboffsets" i 1 subs ltac:(by eexists) Ha
        with "Hp Hcolumn") as "#Htest".
      iApply (flag_access with "[] Htest"). iIntros "!> [$ [Hk $]]". iIntros "[$ $]". done.
    - iIntros "!> %Hpresent !>" (Φ) "(Ha & Hk & HR) HΦ".
      destruct subs as [[|n ns]|]; [done| |discriminate]. iApply wp_left_operand.
      iApply (wp_view_axis _ _ _ "suboffsets" _ _ _ _ _ _ _ ltac:(by eexists) Ha Hk Hkv
        with "Hp Hcolumn Ha Hk HR"). iIntros (v Hv) "Ha Hk HR". wp_bind.
      iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
      iApply (wp_int_ge _ _ _ n 0); [done|done|]. iNext.
      iApply ("HΦ" with "[] [$Ha $Hk $HR]"). by rewrite i2v_bool_Some.
  Qed.

  Lemma wp_indirect_address R a p k kv i cur here next f extra ns (Φ : val -> iProp Σ) :
    has_layout_loc a void* -> has_layout_loc k (it_layout i32) -> has_layout_loc cur void* ->
    val_to_Z kv i32 = Some i -> Z.ltb extra 0 = false ->
    loc_in_bounds p 80 -∗ column_loan R (p +ₗ 64) i 1 (Some (extra :: ns)) -∗
    a ↦ val_of_loc p -∗ k ↦ kv -∗ cur ↦ val_of_loc here -∗ R -∗
    pointer_hop f here extra next -∗
    (a ↦ val_of_loc p -∗ k ↦ kv -∗ cur ↦ val_of_loc here -∗ R -∗
      pointer_hop f here extra next -∗ Φ (val_of_loc next)) -∗
    WP byte_offset (indirect_base cur) (view_axis a "suboffsets" k) {{ Φ }}.
  Proof.
    iIntros (Ha Hk Hcur Hkv Htest) "#Hp #Hcolumn Ha Hk Hcur HR Hhop HΦ".
    rewrite /pointer_hop Htest.
    iDestruct "Hhop" as (v r (Hhere & Hv & ->)) "(Hcell & #Hr & #Hnext)".
    iDestruct (loc_in_bounds_has_alloc_id with "Hr") as %[id Hid].
    destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
    iApply wp_offset_amount.
    iApply (wp_view_axis _ _ _ "suboffsets" _ _ _ _ _ _ _ ltac:(by eexists) Ha Hk Hkv
      with "Hp Hcolumn Ha Hk HR"). iIntros (u Hu) "Ha Hk HR".
    rewrite /byte_offset /indirect_base. wp_bind.
    iApply (wp_ptr_local _ _ _ Hcur with "Hcur"). iIntros "Hcur". wp_bind.
    iApply wp_cast_loc; first apply val_to_of_loc. iNext. wp_bind.
    iApply (wp_deref with "Hcell"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc.
    iApply (wp_add_bytes _ _ _ _ Hu with "Hnext").
    iApply ("HΦ" with "Ha Hk Hcur HR [Hcell]").
    iExists (val_of_loc r), r. by iFrame "Hcell Hr Hnext".
  Qed.
End Address.
