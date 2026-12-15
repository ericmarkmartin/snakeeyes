From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Indexed Branch IntBranch.
From SnakeEyes.Examples.ListPop Require Import Code.

Local Open Scope string_scope.

(* Substitute the arguments and locals in their generated order. *)
Definition pop_blocks get splice size dec (a b c d : loc) :=
  subst_stmt [("receiver",val_of_loc a);("index",val_of_loc b);
    ("item",val_of_loc c);("count",val_of_loc d)] <$>
    f_code (impl_client_list_pop get splice size dec).

Section Frame.
  Context `{!refinedcG Σ}.
  Definition pop_stack a b c d (Φ : val -> iProp Σ) v : iProp Σ :=
    (a ↦|void*| ∗ b ↦|it_layout ssize_t| ∗ c ↦|void*| ∗ d ↦|it_layout ssize_t| ∗ Φ v)%I.

  Lemma wp_pop_frame client get splice size dec p iv i (Φ : val -> iProp Σ) :
    val_to_Z iv ssize_t = Some i ->
    fntbl_entry client (impl_client_list_pop get splice size dec) -∗
    (∀ a b c d, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b (it_layout ssize_t)⌝ -∗
       a ↦ val_of_loc p -∗ b ↦ iv -∗ c ↦|void*| -∗ d ↦|it_layout ssize_t| -∗
       WPs Goto "#0" {{ pop_blocks get splice size dec a b c d, pop_stack a b c d Φ }}) -∗
    WP call_index client p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hbody".
    iApply (wp_call (val_of_loc client) [val_of_loc p; iv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? first ? Ha Hfirst]; subst.
      inversion Hfirst as [|b ? rest ? Hb Hend]; subst. inversion Hend; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|c [|d [|? ?]]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hc & Hd & _)".
      iExists (pop_stack a b c d Φ). iSplitL.
      + iApply ("Hbody" with "[] [] Ha Hb Hc Hd"); done.
      + iIntros (v) "(Ha & Hb & Hc & Hd & Hv)". by iFrame.
  Qed.

  Lemma wp_local_negative b iv i (Φ : val -> iProp Σ) :
    has_layout_loc b (it_layout ssize_t) -> val_to_Z iv ssize_t = Some i ->
    b ↦ iv -∗ (b ↦ iv -∗ Φ (i2v (bool_to_Z (bool_decide (i < 0))) i32)) -∗
    WP ((use{IntOp i64} (Val b)) <{IntOp i64, IntOp i64, i32}
        (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 0 i32)))%E {{ Φ }}.
  Proof.
    iIntros (Hb Hi) "Hb Hnext". iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_lt _ _ _ _ 0); [exact Hi|done|]. iNext. by iApply "Hnext".
  Qed.

  Lemma wp_local_stop b iv i (Φ : val -> iProp Σ) :
    has_layout_loc b (it_layout ssize_t) -> val_to_Z iv ssize_t = Some i ->
    (i+1)%Z ∈ ssize_t ->
    b ↦ iv -∗ (∀ j, ⌜val_to_Z j ssize_t = Some (i+1)%Z⌝ -∗ b ↦ iv -∗ Φ j) -∗
    WP ((use{IntOp i64} (Val b)) +{IntOp i64, IntOp i64}
        (UnOp (CastOp $ IntOp i64) (IntOp i32) (i2v 1 i32)))%E {{ Φ }}.
  Proof.
    iIntros (Hb Hi Hstop) "Hb Hnext". iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_arithop _ _ _ _ i 1 (i+1)); [done|done|done|exact Hstop|].
    iIntros (j Hj). iNext. have Hstep := val_to_of_Z _ _ _ _ Hj. by iApply ("Hnext" with "[] Hb").
  Qed.
End Frame.
