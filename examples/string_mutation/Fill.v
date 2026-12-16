From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack Forward Indexed Ssize Branch IntBranch.
From SnakeEyes.Examples.StringMutation Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition fill_read (client p : loc) (nv jv cv : val) :=
  Call (Val client) [Val p; Val nv; Val jv; Val cv].

Definition fill_blocks read write (a b j x k : loc) :=
  subst_stmt [("receiver", val_of_loc a); ("count", val_of_loc b); ("index", val_of_loc j);
              ("ch", val_of_loc x); ("i", val_of_loc k)] <$>
    f_code (impl_client_fill_read read write).

Ltac fill_jump :=
  iApply wps_goto; [by rewrite /fill_blocks lookup_fmap /=|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Fill.
  Context `{!refinedcG Σ}.
  Implicit Types (I : Z -> iProp Σ) (Φ : val -> iProp Σ).

  (* A write can fail after any number of successful stores. Only the
     success continuation has to supply the next iteration's resources. *)
  Definition fill_step (write p : loc) (cv : val) n I Φ :=
    (□ ∀ i iv, ⌜0 ≤ i < n⌝ -∗ ⌜val_to_Z iv i64 = Some i⌝ -∗ I i -∗
      WP Call (Val write) [Val p; Val iv; Val cv] {{ r,
        ⌜val_to_Z r i32 = Some 0⌝ ∗ I (i+1) ∨
        ⌜val_to_Z r i32 = Some (-1)⌝ ∗ Φ (i2v 4294967295 u32) }})%I.

  Local Definition fill_post a b j x k p nv jv cv Φ v :=
    (a ↦ val_of_loc p ∗ b ↦ nv ∗ j ↦ jv ∗ x ↦ cv ∗ k ↦|it_layout i64| ∗ Φ v)%I.

  Local Lemma wps_fill read write a b j x k p nv jv cv n index ch I Φ i iv (remaining : nat) :
    has_layout_loc a void* -> has_layout_loc b (it_layout i64) ->
    has_layout_loc j (it_layout i64) -> has_layout_loc x (it_layout u32) ->
    has_layout_loc k (it_layout i64) -> val_to_Z nv i64 = Some n ->
    val_to_Z jv i64 = Some index -> val_to_Z cv u32 = Some ch ->
    val_to_Z iv i64 = Some i -> 0 ≤ i -> i + Z.of_nat remaining = Z.max 0 n ->
    a ↦ val_of_loc p -∗ b ↦ nv -∗ j ↦ jv -∗ x ↦ cv -∗ k ↦ iv -∗
    fill_step write p cv n I Φ -∗ I i -∗
    (I (Z.max 0 n) -∗ WP call_index read p jv {{ Φ }}) -∗
    WPs Goto "#1" {{ fill_blocks read write a b j x k, fill_post a b j x k p nv jv cv Φ }}.
  Proof.
    intros Ha Hb Hj Hx Hk Hn Hindex Hch. revert i iv.
    induction remaining as [|remaining IH]; intros i iv Hi Hnonneg Hleft;
      iIntros "Ha Hb Hj Hx Hk #Hstep HI Hread"; fill_jump;
      wps_bind; iApply wp_left_operand;
      iApply (wp_int_local _ _ _ _ _ Hk Hi with "Hk"); iIntros "Hk";
      iApply wp_right_operand; iApply (wp_int_local _ _ _ _ _ Hb Hn with "Hb"); iIntros "Hb";
      iApply (wp_int_lt _ _ _ i n _ Hi Hn).
    - iNext. rewrite bool_decide_false; last lia.
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. fill_jump. wps_bind.
      iApply (wp_load_call read [("receiver", PtrOp); ("index", IntOp i64)]
        [a; j] [val_of_loc p; jv] with "[$Ha $Hj]").
      + by repeat constructor.
      + check_arguments.
      + done.
      + iIntros "(Ha & Hj & _)". have -> : i = Z.max 0 n by lia.
        iApply (wp_wand with "(Hread HI)"). iIntros (r) "Hr". iApply wps_return.
        iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk". by iFrame.
    - iNext. rewrite bool_decide_true; last lia.
      iApply (wps_if _ _ _ _ _ _ _ 1); first done. fill_jump. wps_bind.
      iApply (wp_load_call write [("receiver", PtrOp); ("i", IntOp i64); ("ch", IntOp u32)]
        [a; k; x] [val_of_loc p; iv; cv] with "[$Ha $Hk $Hx]").
      + by repeat constructor.
      + check_arguments.
      + done.
      + iIntros "(Ha & Hk & Hx & _)".
        iPoseProof ("Hstep" $! i iv with "[] [//] HI") as "Hcall"; first by iPureIntro; lia.
        iApply (wp_wand with "Hcall"). iIntros (r) "[[%Hr HI]|[%Hr HΦ]]";
          iApply (wps_if _ _ _ _ _ _ _ _ Hr); fill_jump.
        * fill_jump. iApply (wps_increment _ _ _ _ _ n _ Hk Hi ltac:(lia)
            (val_to_Z_in_range _ _ _ Hn) with "Hk").
          iIntros (u Hu) "Hk".
          iApply (IH (i+1) u Hu with "Ha Hb Hj Hx Hk Hstep HI Hread"); lia.
        * iApply wps_return. iPoseProof (forget_int _ _ _ _ Hk Hi with "Hk") as "Hk".
          by iFrame.
  Qed.

  Lemma wp_fill_read client read write p nv jv cv n index ch I Φ :
    val_to_Z nv i64 = Some n -> val_to_Z jv i64 = Some index -> val_to_Z cv u32 = Some ch ->
    fntbl_entry client (impl_client_fill_read read write) -∗ fill_step write p cv n I Φ -∗
    I 0 -∗ (I (Z.max 0 n) -∗ WP call_index read p jv {{ Φ }}) -∗
    WP fill_read client p nv jv cv {{ Φ }}.
  Proof.
    iIntros (Hn Hindex Hch) "Hfn Hstep HI Hread".
    iApply (wp_call (val_of_loc client) [val_of_loc p; nv; jv; cv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hn).
      constructor; first exact (val_to_Z_length _ _ _ Hindex).
      constructor; [exact (val_to_Z_length _ _ _ Hch)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|j ? last_two ? Hj Hlast]; subst.
      inversion Hlast as [|x ? last ? Hx Hfinal]; subst. inversion Hfinal; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|k [|? ?]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hj & Hx & _)". iDestruct "Hlocals" as "[Hk _]".
      iExists (fill_post a b j x k p nv jv cv Φ). iSplitL.
      + fill_jump. iApply (wps_store _ _ _ (IntOp i64) with "Hk"); first done.
        iIntros (Hk) "Hk".
        iApply (wps_fill _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ (Z.to_nat n) Ha Hb Hj Hx Hk
          Hn Hindex Hch with "Ha Hb Hj Hx Hk Hstep HI Hread"); done || lia.
      + iIntros (v) "(Ha & Hb & Hj & Hx & $ & $)".
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_int _ _ _ _ Hb Hn with "Hb") as "Hb".
        iPoseProof (forget_int _ _ _ _ Hj Hindex with "Hj") as "Hj".
        iPoseProof (forget_int _ _ _ _ Hx Hch with "Hx") as "Hx". by iFrame.
  Qed.
End Fill.
