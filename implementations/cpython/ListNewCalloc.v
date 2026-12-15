From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Branch.
From SnakeEyes.CPython Require Import Fields TruthOps Thread BufferMethods ReferenceWrappers
  ReservePop IndexBounds ListCells ListNewCode ListNewFrame ListNewSpace ListNewFinish.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition list_calloc_call (api a : loc) :=
  (Call (Val api) [@{expr} UnOp (CastOp $ IntOp u64) (IntOp i64) (use{IntOp i64} (Val a));
    UnOp (CastOp $ IntOp u64) (IntOp size_t) (i2v (void*).(ly_size) size_t)])%E.

Section Calloc.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition list_rollback e p Φ :=
    (blank_size p -∗ blank_capacity p -∗ list_null_items p -∗
      WP call_ptr (ln_dec e) p {{ _, WP Call (Val (ln_error e)) [] {{ Φ }} }})%I.

  Definition list_array_result e p n Φ v :=
    (∃ base, ⌜val_to_loc v = Some base⌝ ∗ wp_if_precond base ∗
      if decide (base = NULL_loc) then list_rollback e p Φ else list_commit e p base n Φ)%I.

  Definition list_calloc e p n Φ :=
    (∀ u v, ⌜val_to_Z u u64 = Some n⌝ -∗ ⌜val_to_Z v u64 = Some 8⌝ -∗
      WP Call (Val (ln_calloc e)) [Val u; Val v] {{ list_array_result e p n Φ }})%I.

  Lemma wp_list_calloc e a iv n p Φ (Ψ : val -> iProp Σ) :
    has_layout_loc a (it_layout i64) -> val_to_Z iv i64 = Some n -> 0 ≤ n ->
    a ↦ iv -∗ list_calloc e p n Φ -∗
    (∀ v, a ↦ iv -∗ list_array_result e p n Φ v -∗ Ψ v) -∗
    WP list_calloc_call (ln_calloc e) a {{ Ψ }}.
  Proof.
    iIntros (Ha Hv Hn) "Ha Hcall Hnext".
    iApply wp_call_bind. iApply @wp_value. simpl. iApply wp_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply (wp_integer_cast _ _ _ _ _ Hv (nonnegative_size_t _ _ Hv Hn)).
    iIntros (u Hu). iApply (wp_integer_cast _ _ 8 u64); [done|done|].
    iIntros (v Hk). iApply (wp_wand with "[Hcall]").
    { by iApply ("Hcall" with "[] []"). }
    iIntros (r) "Hr". by iApply ("Hnext" with "Ha Hr").
  Qed.

  Lemma wps_list_new_rollback e f iv n p Φ :
    has_layout_loc (ln_size f) (it_layout i64) -> has_layout_loc (ln_op f) void* ->
    val_to_Z iv i64 = Some n ->
    ln_size f ↦ iv -∗ ln_op f ↦ val_of_loc p -∗ ln_free f ↦|void*| -∗
    blank_size p -∗ blank_capacity p -∗ list_null_items p -∗ list_rollback e p Φ -∗
    WPs Goto "#6" {{ list_new_blocks e f, list_new_post f Φ }}.
  Proof.
    iIntros (Ha Hb Hv) "Ha Hb Hc Hn Hcap Hitems Hrollback".
    iPoseProof ("Hrollback" with "Hn Hcap Hitems") as "Hdec".
    list_new_jump. iApply (wps_reserve_callback _ _ _ _ _ _ _ Hb with "Hb Hdec").
    iIntros "Hb Herror". wps_bind.
    iApply (wp_wand with "Herror"). iIntros (v) "HΦ".
    iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
    by iApply (wps_list_new_return _ _ _ _ _ _ Ha Hv with "Ha Hb Hc HΦ").
  Qed.

  Lemma wps_list_new_array e f iv n p Φ :
    has_layout_loc (ln_size f) (it_layout i64) -> has_layout_loc (ln_op f) void* ->
    val_to_Z iv i64 = Some n -> 0 < n ->
    fntbl_entry (ln_set_size e) impl_Py_SET_SIZE -∗
    ln_size f ↦ iv -∗ ln_op f ↦ val_of_loc p -∗ ln_free f ↦|void*| -∗
    blank_list p -∗ list_calloc e p n Φ -∗
    WPs Goto "#5" {{ list_new_blocks e f, list_new_post f Φ }}.
  Proof.
    iIntros (Ha Hb Hv Hn) "Hset Ha Hb Hc (Hn & Hcap & Hitems) Hcalloc".
    iPoseProof (read_local _ p Hb) as "#Hself". list_new_jump.
    wps_bind. iApply wp_operand.
    iApply (wp_list_calloc _ _ _ _ _ _ _ Ha Hv ltac:(lia) with "Ha Hcalloc").
    iIntros (v) "Ha Hresult". iDestruct "Hresult" as (base Hbase) "[Htest Hresult]".
    iApply (wp_cast_loc _ _ _ _ Hbase). iNext.
    iApply (wps_init_items _ _ _ _ _ _ _ _ Hbase with "Hself Hb Hitems").
    iIntros "Hb (#Hp & %Hl & Hslot)".
    wps_bind. iApply wp_left_operand. wp_bind.
    iApply ("Hself" with "Hb"). iIntros "Hb". wp_bind.
    iApply (wp_get_member _ _ p struct_listobject "ob_item" with "Hp");
      [apply val_to_of_loc|by eexists|]. iNext.
    iApply (wp_reference_load _ _ _ _ Hl Hbase with "Hslot"). iIntros "Hslot".
    destruct (decide (base = NULL_loc)) as [->|Hne].
    - iApply (wp_is_null _ _ Hbase). iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_list_new_rollback _ _ _ _ _ _ Ha Hb Hv
        with "Ha Hb Hc Hn Hcap [Hslot] Hresult").
      iExists v. by iFrame "Hp Hslot".
    - destruct (val_of_to_loc _ _ Hbase) as [->|[_ ->]]; last done.
      iApply (wp_pointer_null with "Htest"). rewrite bool_decide_false; last done.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. list_new_jump.
      iApply (wps_list_new_finish _ _ _ _ _ _ _ Ha Hb Hv
        with "Hset Ha Hb Hc Hn Hcap [Hslot] Hresult"). by iFrame "Hp Hslot".
  Qed.
End Calloc.
