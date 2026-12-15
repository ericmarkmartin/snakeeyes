From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Indexed Unary Branch.
From SnakeEyes.Palladium Require Import ListPop.
Require SnakeEyes.Runtime.SliceIndices.
From SnakeEyes.Examples.ListPop Require Import Code Calls Control Fetch.

Local Open Scope string_scope.
Section Normalize.
  Context `{!refinedcG Σ}.
  Variable get splice size dec : loc.
  Variable p : loc.
  Variable Φ : val -> iProp Σ.

  (* A negative argument plus a nonnegative count fits Py_ssize_t,
     even for the minimum representable argument. *)
  Lemma wps_adjust a b c d iv cv n len :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    has_layout_loc d (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some n -> val_to_Z cv ssize_t = Some len ->
    (n < 0)%Z -> (0 ≤ len)%Z ->
    a ↦ val_of_loc p -∗ b ↦ iv -∗ c ↦|void*| -∗ d ↦ cv -∗
    get_step splice dec p Φ get (n+len)%Z -∗
    WPs Goto "#9" {{ pop_blocks get splice size dec a b c d, pop_stack a b c d Φ }}.
  Proof.
    iIntros (Ha Hb Hd Hi Hc Hneg Hpos) "Ha Hb Hc Hd Hget".
    iApply wps_goto. { rewrite /pop_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply wp_left_operand. iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (wp_int_local _ _ _ _ _ Hd Hc with "Hd"). iIntros "Hd".
    iApply (wp_int_arithop _ _ _ _ n len (n+len)); [done|done|done| |].
    { have [? ?] := val_to_Z_in_range _ _ _ Hi. have [? ?] := val_to_Z_in_range _ _ _ Hc.
      change ((n+len)%Z ∈ ssize_t). split; lia. }
    iIntros (j Hj). iNext. have Hsum := val_to_of_Z _ _ _ _ Hj.
    iDestruct (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
    iDestruct (forget_int _ _ _ _ Hd Hc with "Hd") as "Hd".
    iApply (wps_store _ _ _ (IntOp ssize_t) with "Hb"); first exact (val_to_Z_length _ _ _ Hsum).
    iIntros (_) "Hb". by iApply (wps_fetch _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hsum
      with "Ha Hb Hc Hd Hget").
  Qed.

  Lemma wps_load_size a b c d iv n count :
    has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
    val_to_Z iv ssize_t = Some n -> (n < 0)%Z ->
    a ↦ val_of_loc p -∗ b ↦ iv -∗ c ↦|void*| -∗ d ↦|it_layout ssize_t| -∗
    WP call_ptr size p {{ v, ⌜val_to_Z v ssize_t = Some (Z.of_nat count)⌝ ∗
      get_step splice dec p Φ get (n + Z.of_nat count)%Z }} -∗
    WPs Goto "#8" {{ pop_blocks get splice size dec a b c d, pop_stack a b c d Φ }}.
  Proof.
    iIntros (Ha Hb Hi Hneg) "Ha Hb Hc Hd Hsize".
    iApply wps_goto. { rewrite /pop_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_wand with "Hsize"). iIntros (cv) "[%Hcv Hget]".
    iApply (wps_store _ _ _ (IntOp ssize_t) with "Hd"); first exact (val_to_Z_length _ _ _ Hcv).
    iIntros (Hd) "Hd". wps_bind. iApply (wp_local_negative _ _ _ _ Hd Hcv with "Hd"). iIntros "Hd".
    iApply wps_if; first apply i2v_bool_Some.
    have Hnot : ¬ (Z.of_nat count < 0)%Z by lia. rewrite (bool_decide_false _ Hnot). simpl.
    iApply wps_goto. { rewrite /pop_blocks lookup_fmap. reflexivity. }
    iNext. simpl.
    iApply (wps_adjust a b c d iv cv n (Z.of_nat count) with "Ha Hb Hc Hd Hget"); try done; lia.
  Qed.

  Lemma wp_pop_steps client iv n count :
    val_to_Z iv ssize_t = Some n ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    pop_steps splice dec p Φ get size count n -∗
    WP call_index client p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hrun".
    iApply (wp_pop_frame _ _ _ _ _ _ _ _ _ Hi with "Hfn").
    iIntros (a b c d Ha Hb) "Ha Hb Hc Hd".
    iApply wps_goto. { rewrite /pop_blocks lookup_fmap. reflexivity. }
    iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
    iApply (wp_local_negative _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply wps_if; first apply i2v_bool_Some.
    iEval (rewrite /pop_steps /pop_index /SliceIndices.offset) in "Hrun".
    destruct (decide (n < 0)%Z) as [Hneg|Hpos].
    - rewrite (bool_decide_true _ Hneg). iEval (rewrite (proj2 (Z.ltb_lt _ _) Hneg)) in "Hrun".
      by iApply (wps_load_size a b c d iv n count with "Ha Hb Hc Hd Hrun").
    - rewrite (bool_decide_false _ Hpos).
      have Hge : (0 ≤ n)%Z by lia.
      iEval (rewrite (proj2 (Z.ltb_ge _ _) Hge)) in "Hrun".
      iApply wps_goto. { rewrite /pop_blocks lookup_fmap. reflexivity. }
      iNext. simpl.
      by iApply (wps_fetch _ _ _ _ _ _ _ _ _ _ _ _ Ha Hb Hi with "Ha Hb Hc Hd Hrun").
  Qed.
End Normalize.
