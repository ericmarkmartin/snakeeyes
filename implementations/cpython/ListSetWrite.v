From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Memory Indexed SequenceStorage.
From SnakeEyes.CAPI Require Import Branch Stack PointerArray.
From SnakeEyes.CPython Require Import Fields ReferenceWrappers ListSetCode ListCells ListWrite ListSlots
  ListSlotUpdate ListSetFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Lemma at_index_lookup {A} (xs : list A) i old :
  at_index xs i = Some old -> xs !! (Z.to_nat i) = Some old.
Proof.
  rewrite /at_index. destruct (i <? 0)%Z; first done.
  generalize (Z.to_nat i). induction xs; intros [|k]; simpl; try done. by apply IHxs.
Qed.

Lemma at_index_fmap {A B} (f : A -> B) xs i :
  at_index (f <$> xs) i = f <$> at_index xs i.
Proof.
  rewrite /at_index. destruct (i <? 0)%Z; first done.
  generalize (Z.to_nat i). induction xs; intros [|k]; simpl; done.
Qed.

Lemma replace_at_fmap {A B} (f : A -> B) xs i q :
  f <$> replace_at xs i q = replace_at (f <$> xs) i (f q).
Proof. by rewrite /replace_at fmap_app fmap_take fmap_cons fmap_drop. Qed.

Section Update.
  Context `{!refinedcG Σ}.
  Variable token : allocation_domain -> loc -> nat -> iProp Σ.

  Lemma list_slots_replace base xs cap i old q :
    at_index xs i = Some old -> list_slots token base xs cap -∗
    ⌜has_layout_loc (base offset{void*}ₗ i) void*⌝ ∗
    (base offset{void*}ₗ i) ↦ val_of_loc old ∗
    ((base offset{void*}ₗ i) ↦ val_of_loc q -∗ list_slots token base (replace_at xs i q) cap).
  Proof.
    iIntros (Hindex) "Hslots".
    have Hlen := replace_at_length _ _ q _ Hindex.
    have Hlookup := at_index_lookup _ _ _ Hindex.
    unfold at_index in Hindex. destruct (i <? 0)%Z eqn:Hi; first done.
    apply Z.ltb_ge in Hi.
    iDestruct (list_slots_modify with "Hslots") as "[Harray Hclose]".
    iDestruct (pointer_array_cell _ _ _ _ _ Hlookup with "Harray") as "(%Hl & Hold & Hback)".
    rewrite (Z2Nat.id i Hi) in Hl. iEval (rewrite (Z2Nat.id i Hi)) in "Hold Hback".
    iFrame "Hold". iSplit; first done.
    iIntros "Hq". iApply ("Hclose" with "[] [Hq Hback]"); first done.
    rewrite /replace_at -insert_take_drop; last exact (lookup_lt_Some _ _ _ Hlookup).
    by iApply "Hback".
  Qed.

  (* The previous value may be a pointer or eight zero bytes from
     calloc. Preserve its exact byte representation in the temporary,
     through the pointer load and its later use by Py_XDECREF. *)
  Lemma wps_setitem_exchange_raw env msg xdec f p base iv i old raw q Φ :
    has_layout_loc (si_self f) void* -> has_layout_loc (si_index f) (it_layout i64) ->
    has_layout_loc (si_value f) void* -> val_to_Z iv i64 = Some i ->
    val_to_loc raw = Some old -> has_layout_loc (base offset{void*}ₗ i) void* ->
    si_self f ↦ val_of_loc p -∗ si_index f ↦ iv -∗ si_value f ↦ val_of_loc q -∗
    si_tmp f ↦|void*| -∗ list_items p base -∗ (base offset{void*}ₗ i) ↦ raw -∗
    (⌜has_layout_loc (si_tmp f) void*⌝ -∗
      si_self f ↦|void*| -∗ si_index f ↦|it_layout i64| -∗ si_value f ↦|void*| -∗
      si_tmp f ↦ raw -∗ list_items p base -∗
      (base offset{void*}ₗ i) ↦ val_of_loc q -∗
      WPs (expr: Call (Val xdec) [@{expr} UnOp (CastOp $ PtrOp) PtrOp (use{PtrOp} (Val (si_tmp f)))];
        Val (si_ret f) <-{IntOp i32} i2v 0 i32; Goto "end")
        {{ setitem_blocks env msg xdec f, Φ }}) -∗
    WPs Goto "#2" {{ setitem_blocks env msg xdec f, Φ }}.
  Proof.
    iIntros (Hs Hb Hc Hiv Hraw Hslot) "Hs Hb Hc Hm Hitems Hold Hnext".
    iPoseProof (heap_mapsto_loc_in_bounds_0 with "Hold") as "#Bslot".
    iPoseProof (read_local _ p Hs) as "#Hself".
    iPoseProof (read_list_items _ _ _ base with "Hself") as "#Harray".
    setitem_jump. wps_bind. wp_bind.
    iApply (wp_int_local _ _ _ _ _ Hb Hiv with "Hb"). iIntros "Hb".
    set table := (!{PtrOp} ((!{PtrOp} (Val (si_self f))) at{struct_listobject} "ob_item"))%E.
    wp_bind. subst table. iApply ("Harray" with "[$Hs $Hitems]"). iIntros "[Hs Hitems]".
    wp_bind. iApply (wp_ptr_offset with "Bslot"); [apply val_to_of_loc|done|]. iNext.
    iApply (wp_reference_load _ _ _ _ Hslot Hraw with "Hold"). iIntros "Hold".
    iApply (wps_store _ _ _ PtrOp with "Hm"); first exact (val_to_loc_length raw (ex_intro _ _ Hraw)).
    iIntros (Hm) "Hm". wps_bind.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    iPoseProof (forget_reference _ _ _ Hslot Hraw with "Hold") as "Hold".
    iApply (wps_list_item _ _ _ _ _ _ _ _ _ _ _ Hb Hiv with "Hself Hs Hb Hitems Hold").
    iIntros "Hs Hb Hitems Hq".
    iPoseProof (forget_pointer _ _ Hs with "Hs") as "Hs".
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iPoseProof (forget_int _ _ _ _ Hb Hiv with "Hb") as "Hb".
    by iApply ("Hnext" with "[] Hs Hb Hc Hm Hitems Hq").
  Qed.

  (* A successful write exposes the displaced pointer and the entire
     updated array to the release continuation. No slot is borrowed across
     that call, so a reentrant finalizer may change the list again. *)
  Lemma wps_setitem_exchange env msg xdec f p base xs cap iv i old q Φ :
    has_layout_loc (si_self f) void* -> has_layout_loc (si_index f) (it_layout i64) ->
    has_layout_loc (si_value f) void* -> val_to_Z iv i64 = Some i ->
    at_index xs i = Some old ->
    si_self f ↦ val_of_loc p -∗ si_index f ↦ iv -∗ si_value f ↦ val_of_loc q -∗
    si_tmp f ↦|void*| -∗ list_items p base -∗ list_slots token base xs cap -∗
    (⌜has_layout_loc (si_tmp f) void*⌝ -∗
      si_self f ↦|void*| -∗ si_index f ↦|it_layout i64| -∗ si_value f ↦|void*| -∗
      si_tmp f ↦ val_of_loc old -∗ list_items p base -∗
      list_slots token base (replace_at xs i q) cap -∗
      WPs (expr: Call (Val xdec) [@{expr} UnOp (CastOp $ PtrOp) PtrOp (use{PtrOp} (Val (si_tmp f)))];
        Val (si_ret f) <-{IntOp i32} i2v 0 i32; Goto "end")
        {{ setitem_blocks env msg xdec f, Φ }}) -∗
    WPs Goto "#2" {{ setitem_blocks env msg xdec f, Φ }}.
  Proof.
    iIntros (Hs Hb Hc Hiv Hindex) "Hs Hb Hc Hm Hitems Hslots Hnext".
    iDestruct (list_slots_replace _ _ _ _ _ q Hindex with "Hslots") as "(%Hslot & Hold & Hclose)".
    iApply (wps_setitem_exchange_raw _ _ _ _ _ _ _ _ _ _ _ _ Hs Hb Hc Hiv
      (val_to_of_loc old) Hslot with "Hs Hb Hc Hm Hitems Hold").
    iIntros (Hm) "Hs Hb Hc Hm Hitems Hq".
    by iApply ("Hnext" with "[] Hs Hb Hc Hm Hitems (Hclose Hq)").
  Qed.
End Update.
