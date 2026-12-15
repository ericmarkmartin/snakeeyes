From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Branch.
From SnakeEyes.CPython Require Import Fields TruthDispatch TypeChecks Probe SequenceCheck Payload TypeCode.

Local Open Scope string_scope.

Lemma type_layouts :
  ly_size struct__typeobject = 416%nat /\
  offset_of (sl_members struct__typeobject) "tp_base" = Some 256%nat /\
  offset_of (sl_members struct__typeobject) "tp_mro" = Some 344%nat /\
  offset_of (sl_members struct__typeobject) "tp_flags" = Some 168%nat /\
  ly_size struct_tupleobject = 32%nat /\
  offset_of (sl_members struct_tupleobject) "ob_item" = Some 24%nat /\
  offset_of (sl_members struct_varobject) "ob_size" = Some 16%nat.
Proof. done. Qed.

Section TypeOps.
  Context `{!refinedcG Σ}.

  (* A tuple's variable-sized payload begins at ob_item. The C declaration
     has one element. Every additional cell is justified by its own
     allocation bounds and ownership at the computed offset. *)
  Definition tuple_addr m i :=
    ((m at{struct_tupleobject}ₗ "ob_item") offset{void*}ₗ i).

  Definition tuple_entry m i t : iProp Σ :=
    (loc_in_bounds m (ly_size struct_tupleobject) ∗ loc_in_bounds (tuple_addr m i) 0 ∗
      ⌜has_layout_loc (tuple_addr m i) void*⌝ ∗ ∃ q, tuple_addr m i ↦{q} val_of_loc t)%I.

  Fixpoint tuple_entries m i (items : list loc) : iProp Σ :=
    match items with
    | [] => emp
    | x :: xs => tuple_entry m i x ∗ tuple_entries m (i + 1) xs
    end%I.

  Fixpoint live_types (R : iProp Σ) (types : list loc) : iProp Σ :=
    match types with
    | [] => True
    | t :: ts => valid_pointer R t ∗ live_types R ts
    end%I.

  Global Instance live_types_persistent R types : Persistent (live_types R types).
  Proof. induction types; simpl; apply _. Qed.

  Lemma read_PyTuple_GET_SIZE api get_size p n :
    fntbl_entry get_size impl_Py_SIZE -∗
    fntbl_entry api (impl_PyTuple_GET_SIZE get_size) -∗
    reads_size (var_size p n) (call_ptr api p) n.
  Proof. apply (read_cached_prefix "tuple"). discriminate. Qed.

  Lemma read_type_equal P Q R e e' p q :
    valid_pointer R p -∗ valid_pointer R q -∗
    reads_ptr P e p -∗ reads_ptr Q e' q -∗
    reads_flag (P ∗ Q ∗ R) (BinOp (EqOp i32) PtrOp PtrOp e e') (same_type p q).
  Proof.
    iIntros "#Hp #Hq #Hfirst #Hsecond !>" (Φ) "(HP & HQ & HR) HΦ".
    iAssert (loc_in_bounds p 0) as "#Hbp". { iDestruct ("Hp" with "HR") as "[$ _]". }
    iAssert (loc_in_bounds q 0) as "#Hbq". { iDestruct ("Hq" with "HR") as "[$ _]". }
    iApply wp_left_operand. iApply ("Hfirst" with "HP"). iIntros "HP".
    set pv := val_of_loc p. wp_bind. subst pv.
    iApply ("Hsecond" with "HQ"). iIntros "HQ".
    iApply (wp_ptr_relop with "Hbp Hbq");
      [apply val_to_of_loc|apply val_to_of_loc|apply val_of_Z_bool|done|].
    iSplit. { iDestruct ("Hp" with "HR") as "[_ $]". }
    iSplit. { iDestruct ("Hq" with "HR") as "[_ $]". }
    iNext. iApply ("HΦ" with "[] [$HP $HQ $HR]"). by rewrite i2v_bool_Some.
  Qed.

  Lemma wp_int_local a it v n (Φ : val -> iProp Σ) :
    has_layout_loc a (it_layout it) -> val_to_Z v it = Some n ->
    a ↦ v -∗ (a ↦ v -∗ Φ v) -∗ WP (use{IntOp it} (Val a))%E {{ Φ }}.
  Proof.
    iIntros (Ha Hv) "Ha HΦ".
    iApply (wp_deref with "Ha");
      [by right|apply val_to_of_loc|done|exact (val_to_Z_length _ _ _ Hv)|].
    iNext. iIntros (st) "Ha". rewrite (mem_cast_id_int _ _ _ Hv). by iApply "HΦ".
  Qed.

  Lemma forget_int a it v n :
    has_layout_loc a (it_layout it) -> val_to_Z v it = Some n ->
    a ↦ v -∗ a ↦|it_layout it|.
  Proof.
    iIntros (Ha Hv) "Ha". have Hlength := val_to_Z_length _ _ _ Hv. iExists v. by iFrame.
  Qed.

  Definition tuple_item_expr (a index : loc) : expr :=
    (use{PtrOp} (((UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))) at{struct_tupleobject} "ob_item")
      at_offset{void*, PtrOp, IntOp ssize_t} (use{IntOp ssize_t} (Val index))))%E.

  Lemma read_tuple_item a index m iv i t :
    has_layout_loc a void* -> has_layout_loc index (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some i ->
    ⊢ reads_ptr (a ↦ val_of_loc m ∗ index ↦ iv ∗ tuple_entry m i t)
        (tuple_item_expr a index) t.
  Proof.
    intros Ha Hindex Hi. iIntros "!>" (Φ) "(Ha & Hindex & Hentry) HΦ".
    iDestruct "Hentry" as "(#Hm & #Hitem & %Hlayout & Hcell)".
    iDestruct "Hcell" as (q) "Hcell".
    iPoseProof (read_local a m Ha) as "#Hlocal".
    iPoseProof (read_cast with "Hlocal") as "#Hcast".
    rewrite /tuple_item_expr. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hindex Hi with "Hindex"). iIntros "Hindex".
    set arg := UnOp (CastOp PtrOp) PtrOp (use{PtrOp} (Val a))%E. wp_bind. subst arg.
    iApply ("Hcast" with "Ha"). iIntros "Ha". wp_bind.
    iApply (wp_get_member with "Hm"); [apply val_to_of_loc|by eexists|].
    iNext.
    wp_bind. iApply (wp_ptr_offset with "Hitem"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_deref with "Hcell"); [by right|apply val_to_of_loc|done|apply val_of_loc_n_length|].
    iNext. iIntros (st) "Hcell". rewrite mem_cast_id_loc.
    iApply ("HΦ" with "[$Ha $Hindex Hcell]"). iFrame "Hm Hitem". iSplit; first done.
    by iExists q.
  Qed.
End TypeOps.
