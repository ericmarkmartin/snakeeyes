From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import BufferLayout.
From SnakeEyes.CAPI Require Import Branch Stack Ssize BufferLayout.
From SnakeEyes.CPython Require Import Fields TruthOps Probe Payload ReferenceWrappers Thread
  GeometryCode BufferVectors BufferAxis BufferColumns.

Local Open Scope string_scope.
Local Notation view := struct_opaque_buffer.

Lemma geometry_offsets p :
  ly_size view = 80%nat /\
  p at{view}ₗ "buf" = p /\ p at{view}ₗ "obj" = (p +ₗ 8) /\
  p at{view}ₗ "len" = (p +ₗ 16) /\ p at{view}ₗ "itemsize" = (p +ₗ 24) /\
  p at{view}ₗ "readonly" = (p +ₗ 32) /\ p at{view}ₗ "ndim" = (p +ₗ 36) /\
  p at{view}ₗ "format" = (p +ₗ 40) /\ p at{view}ₗ "shape" = (p +ₗ 48) /\
  p at{view}ₗ "strides" = (p +ₗ 56) /\ p at{view}ₗ "suboffsets" = (p +ₗ 64) /\
  p at{view}ₗ "internal" = (p +ₗ 72).
Proof. repeat split; change ((p +ₗ 0) = p); by rewrite shift_loc_0. Qed.

Definition view_address (a : loc) name := ((!{PtrOp} (Val a)) at{view} name)%E.
Definition view_pointer a name := (use{PtrOp} (view_address a name))%E.
Definition view_ndim a := (use{IntOp i32} (view_address a "ndim"))%E.
Definition view_size a name := (use{IntOp i64} (view_address a name))%E.
Definition view_axis a name k := (use{IntOp i64} (axis_offset (view_pointer a name) k))%E.

Section Fields.
  Context `{!refinedcG Σ}.

  Lemma view_bounds p base g :
    geometry_fields p base g -∗ loc_in_bounds p 80.
  Proof. iIntros "[$ _]". Qed.

  Lemma dimensions_fit p base g :
    geometry_fields p base g -∗ ⌜Z.of_nat (dimensions g) ∈ i32⌝.
  Proof.
    iIntros "(_ & _ & _ & _ & [_ Hdim] & _)".
    iDestruct "Hdim" as (v Hv) "_". iPureIntro. exact (val_to_Z_in_range _ _ _ Hv).
  Qed.

  Lemma read_view_address a p name :
    is_Some (index_of (sl_members view) name) -> has_layout_loc a void* ->
    loc_in_bounds p 80 -∗ reads_ptr (a ↦ val_of_loc p) (view_address a name) (p at{view}ₗ name).
  Proof.
    iIntros (Hname Ha) "#Hb !>". iIntros (Φ) "Ha HΦ".
    rewrite /view_address. wp_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_get_member _ _ p view with "Hb"); [apply val_to_of_loc|done|]. iNext. by iApply "HΦ".
  Qed.

  Lemma read_view_ndim a p base g :
    has_layout_loc a void* ->
    ⊢ reads_dim (a ↦ val_of_loc p ∗ geometry_fields p base g) (view_ndim a)
         (Z.of_nat (dimensions g)).
  Proof.
    iIntros (Ha) "!>". iIntros (Φ) "[Ha (#Hb & Hbuf & Hlen & Hitem & [%Hdim Hdim] & Hrest)] HΦ".
    iDestruct "Hdim" as (v Hv) "Hdim".
    iPoseProof (read_view_address a p "ndim" ltac:(by eexists) Ha with "Hb") as "#Haddr".
    rewrite /view_ndim. wp_bind. iApply ("Haddr" with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hdim Hv with "Hdim"). iIntros "Hdim".
    iApply ("HΦ" with "[] [$Ha $Hb $Hbuf $Hlen $Hitem $Hrest Hdim]"); first done.
    iSplit; first done. iExists v. by iFrame.
  Qed.

  Lemma read_view_number a p name addr n base g :
    is_Some (index_of (sl_members view) name) -> has_layout_loc a void* ->
    p at{view}ₗ name = addr ->
    (□ (geometry_fields p base g -∗ number addr n ∗ (number addr n -∗ geometry_fields p base g))) -∗
    reads_size (a ↦ val_of_loc p ∗ geometry_fields p base g) (view_size a name) n.
  Proof.
    iIntros (Hname Ha <-) "#Hloan !>". iIntros (Φ) "[Ha Hview] HΦ".
    iDestruct (view_bounds with "Hview") as "#Hb".
    iDestruct ("Hloan" with "Hview") as "[Hcell Hclose]". iDestruct "Hcell" as (v [Hl Hv]) "Hcell".
    iPoseProof (read_view_address a p name Hname Ha with "Hb") as "#Haddr".
    rewrite /view_size. wp_bind. iApply ("Haddr" with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hl Hv with "Hcell"). iIntros "Hcell".
    iApply ("HΦ" with "[] [$Ha Hclose Hcell]"); first done.
    iApply "Hclose". iExists v. by iFrame.
  Qed.

  Lemma read_view_length a p base g :
    has_layout_loc a void* ->
    ⊢ reads_size (a ↦ val_of_loc p ∗ geometry_fields p base g) (view_size a "len") (byte_count g).
  Proof.
    intros Ha. iApply (read_view_number _ _ _ (p +ₗ 16)); [by eexists|done|done|].
    iIntros "!> (Hp & Hbuf & Hlen & Hrest)". iFrame "Hlen". iIntros "Hlen". by iFrame.
  Qed.

  Lemma read_item_width a p base g :
    has_layout_loc a void* ->
    ⊢ reads_size (a ↦ val_of_loc p ∗ geometry_fields p base g) (view_size a "itemsize") (item_bytes g).
  Proof.
    intros Ha. iApply (read_view_number _ _ _ (p +ₗ 24)); [by eexists|done|done|].
    iIntros "!> (Hp & Hbuf & Hlen & Hitem & Hrest)". iFrame "Hitem". iIntros "Hitem". by iFrame.
  Qed.

  Lemma wp_view_pointer a p name q (Φ : val -> iProp Σ) :
    is_Some (index_of (sl_members view) name) -> has_layout_loc a void* ->
    loc_in_bounds p 80 -∗ a ↦ val_of_loc p -∗ pointer_cell (p at{view}ₗ name) q -∗
    (∀ v, ⌜val_to_loc v = Some q⌝ -∗ a ↦ val_of_loc p -∗ pointer_cell (p at{view}ₗ name) q -∗ Φ v) -∗
    WP view_pointer a name {{ Φ }}.
  Proof.
    iIntros (Hname Ha) "#Hb Ha Hcell HΦ". iDestruct "Hcell" as (v [Hl Hv]) "Hcell".
    iPoseProof (read_view_address a p name Hname Ha with "Hb") as "#Haddr".
    rewrite /view_pointer. wp_bind. iApply ("Haddr" with "Ha"). iIntros "Ha".
    iApply (wp_reference_load _ _ _ _ Hl Hv with "Hcell"). iIntros "Hcell".
    iApply ("HΦ" with "[] Ha [Hcell]"); first done. iExists v. by iFrame.
  Qed.

  Lemma read_view_pointer a p name q :
    is_Some (index_of (sl_members view) name) -> has_layout_loc a void* ->
    loc_in_bounds p 80 -∗ loc_in_bounds q 0 -∗
    reads_ptr (a ↦ val_of_loc p ∗ pointer_cell (p at{view}ₗ name) q) (view_pointer a name) q.
  Proof.
    iIntros (Hname Ha) "#Hb #Hq !>". iIntros (Φ) "[Ha Hcell] HΦ".
    iApply (wp_view_pointer _ _ _ _ _ Hname Ha with "Hb Ha Hcell").
    iIntros (v Hv) "Ha Hcell".
    iDestruct (loc_in_bounds_has_alloc_id with "Hq") as %[id Hid].
    destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
    by iApply ("HΦ" with "[$Ha $Hcell]").
  Qed.

  Definition column_test (positive : bool) a name :=
    BinOp (if positive then NeOp i32 else EqOp i32) PtrOp PtrOp (view_pointer a name) (Val NULL_loc).

  Lemma read_column_test positive R a p name i step xs :
    is_Some (index_of (sl_members view) name) -> has_layout_loc a void* ->
    loc_in_bounds p 80 -∗ column_loan R (p at{view}ₗ name) i step xs -∗
    reads_flag (a ↦ val_of_loc p ∗ R) (column_test positive a name)
      (if positive then present xs else negb (present xs)).
  Proof.
    iIntros (Hname Ha) "#Hb #Hloan !>". iIntros (Φ) "[Ha HR] HΦ".
    iDestruct ("Hloan" with "HR") as (q) "[[Hcell Hxs] Hclose]".
    rewrite /column_test. iApply wp_left_operand.
    iApply (wp_view_pointer _ _ _ _ _ Hname Ha with "Hb Ha Hcell"). iIntros (v Hv) "Ha Hcell".
    destruct xs as [ns|].
    - iDestruct "Hxs" as "[#Hq Hns]".
      iPoseProof ("Hclose" with "[$Hcell $Hq $Hns]") as "HR".
      iDestruct (loc_in_bounds_has_alloc_id with "Hq") as %[id Hid].
      destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done. destruct positive.
      + iApply (wp_not_null with "[]"); first by iApply wp_if_precond_alloc.
        rewrite (bool_decide_true (q <> NULL_loc)); last by intros ->.
        by iApply ("HΦ" with "[] [$Ha $HR]").
      + iApply (wp_test_nonnull with "Hq"). by iApply ("HΦ" with "[] [$Ha $HR]").
    - iDestruct "Hxs" as %->. iPoseProof ("Hclose" with "[$Hcell]") as "HR"; first done.
      destruct positive.
      + iApply (wp_reference_test _ _ _ Hv with "[]"); first iApply wp_if_precond_null.
        rewrite (bool_decide_false (NULL_loc <> NULL_loc)); last by intros H; apply H.
        by iApply ("HΦ" with "[] [$Ha $HR]").
      + iApply (wp_is_null _ _ Hv). by iApply ("HΦ" with "[] [$Ha $HR]").
  Qed.

  Lemma wp_view_axis R a p name k kv i step n ns (Φ : val -> iProp Σ) :
    is_Some (index_of (sl_members view) name) -> has_layout_loc a void* ->
    has_layout_loc k (it_layout i32) -> val_to_Z kv i32 = Some i ->
    loc_in_bounds p 80 -∗ column_loan R (p at{view}ₗ name) i step (Some (n :: ns)) -∗
    a ↦ val_of_loc p -∗ k ↦ kv -∗ R -∗
    (∀ v, ⌜val_to_Z v i64 = Some n⌝ -∗ a ↦ val_of_loc p -∗ k ↦ kv -∗ R -∗ Φ v) -∗
    WP view_axis a name k {{ Φ }}.
  Proof.
    iIntros (Hname Ha Hk Hkv) "#Hb #Hloan Ha Hk HR HΦ".
    iDestruct ("Hloan" with "HR") as (q) "[(Hcell & #Hq & Hn & Hns) Hclose]".
    iPoseProof (read_view_pointer _ _ _ _ Hname Ha with "Hb Hq") as "#Hread".
    iApply (wp_axis_read _ _ _ _ _ _ _ _ _ Hk Hkv with "Hread Hk [$Ha $Hcell] Hn").
    iIntros (v Hv) "Hk [Ha Hcell] Hn".
    iApply ("HΦ" with "[] Ha Hk [Hcell Hn Hns Hclose]"); first done.
    by iApply ("Hclose" with "[$Hcell $Hq $Hn $Hns]").
  Qed.
End Fields.
