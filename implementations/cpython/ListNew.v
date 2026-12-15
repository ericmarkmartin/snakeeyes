From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import Fields LongWord ListNewCode ListNewFrame
  ListNewStart ListNewObject ListNewSpace ListNewFinish ListNewCalloc.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Create.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition list_initialize e n Φ p :=
    (blank_list p ∗ if decide (n = 0) then list_commit e p NULL_loc n Φ
      else list_calloc e p n Φ)%I.

  Definition list_new_entries e api :=
    (fntbl_entry api (list_new_body e) ∗ list_pool_entries e ∗
      fntbl_entry (ln_set_size e) impl_Py_SET_SIZE)%I.

  Definition list_create_inputs e n Φ :=
    (if decide (n < 0) then WP new_bad_size e {{ _, Φ (val_of_loc NULL_loc) }}
     else list_source e (Φ (val_of_loc NULL_loc)) (list_initialize e n Φ))%I.

  Lemma wps_list_initialize e f iv n p Φ :
    has_layout_loc (ln_size f) (it_layout i64) -> has_layout_loc (ln_op f) void* ->
    val_to_Z iv i64 = Some n -> 0 ≤ n ->
    fntbl_entry (ln_set_size e) impl_Py_SET_SIZE -∗
    ln_size f ↦ iv -∗ ln_op f ↦ val_of_loc p -∗ ln_free f ↦|void*| -∗
    list_initialize e n Φ p -∗
    WPs Goto "#2" {{ list_new_blocks e f, list_new_post f Φ }}.
  Proof.
    iIntros (Ha Hb Hv Hn) "Hset Ha Hb Hc [Hblank Hinit]".
    list_new_jump. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ha Hv with "Ha"). iIntros "Ha".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_le _ _ _ n 0); [done|done|]. iNext.
    destruct (decide (n = 0)) as [->|Hpos].
    - rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      list_new_jump. iDestruct "Hblank" as "(Hn & Hcap & Hitems)".
      iPoseProof (read_local _ p Hb) as "#Hself".
      iApply (wps_init_items _ _ _ _ _ _ _ _ (val_to_of_loc NULL_loc) with "Hself Hb Hitems").
      iIntros "Hb Hitems".
      by iApply (wps_list_new_finish _ _ _ _ _ _ _ Ha Hb Hv
        with "Hset Ha Hb Hc Hn Hcap Hitems Hinit").
    - rewrite bool_decide_false; last lia. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      by iApply (wps_list_new_array _ _ _ _ _ _ Ha Hb Hv ltac:(lia)
        with "Hset Ha Hb Hc Hblank Hinit").
  Qed.

  (* The public implementation handles both origins of the header,
     zero-sized lists, allocation failures at either stage, and
     negative sizes. Only the internal calls appear in the protocol. *)
  Theorem wp_PyList_New_at e api iv n Φ :
    val_to_Z iv i64 = Some n ->
    list_new_entries e api -∗ list_create_inputs e n Φ -∗
    WP Call (Val api) [Val iv] {{ Φ }}.
  Proof.
    iIntros (Hv) "(Hfn & Hpool & Hset) Hinput".
    iApply (wp_list_new_start _ _ _ _ _ Hv with "Hfn").
    rewrite /list_create_inputs. destruct (decide (n < 0)); first done.
    iIntros (f Ha) "Ha Hb Hc".
    iApply (wps_list_object _ _ _ _ _ _ Ha Hv with "Hpool Ha Hb Hc Hinput").
    iIntros (p Hb) "Ha Hb Hc Hinit".
    by iApply (wps_list_initialize _ _ _ _ _ _ Ha Hb Hv ltac:(lia)
      with "Hset Ha Hb Hc Hinit").
  Qed.
End Create.
