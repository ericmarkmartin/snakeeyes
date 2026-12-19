From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Forward Parameters Text Branch.
From SnakeEyes.Examples.WriteEqual Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition write_equal (client p : loc) (iv cv : val) (q : loc) (nv : val) :=
  Call (Val client) [Val p; Val iv; Val cv; Val q; Val nv].

Definition write_equal_params : list parameter :=
  [("obj", PtrOp); ("index", IntOp i64); ("ch", IntOp u32); ("str", PtrOp); ("size", IntOp i64)].

Definition write_equal_blocks equal write (ls : list loc) :=
  let fn := impl_client_write_equal equal write in
  subst_stmt (zip (f_args fn).*1 (val_of_loc <$> ls)) <$> f_code fn.

Ltac write_equal_go :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Body.
  Context `{!refinedcG Σ}.

  (* The successful write transfers control to the comparison. A
     failed write bypasses it and returns the exact error indicator. *)
  Lemma wp_write_equal client equal write (p : loc) iv cv q nv i ch n (Φ : val -> iProp Σ) :
    val_to_Z iv i64 = Some i -> val_to_Z cv u32 = Some ch -> val_to_Z nv i64 = Some n ->
    fntbl_entry client (impl_client_write_equal equal write) -∗
    WP Call (Val write) [Val p; Val iv; Val cv] {{ r,
      ⌜val_to_Z r i32 = Some 0⌝ ∗ WP sized_expr equal (p,q,nv) {{ Φ }} ∨
      ⌜val_to_Z r i32 = Some (-1)⌝ ∗ Φ (i2v (-1) i32) }} -∗
    WP write_equal client p iv cv q nv {{ Φ }}.
  Proof.
    iIntros (Hi Hch Hn) "Hfn Hrun".
    have Hargs : Forall2 well_typed [val_of_loc p; iv; cv; val_of_loc q; nv] write_equal_params.
    { unfold write_equal_params. check_arguments. }
    have Hframe : parameter_frame write_equal_params (impl_client_write_equal equal write)
        (write_equal_blocks equal write).
    { split; first done. split; first done. split; first done. intros ls _. by rewrite app_nil_r. }
    iApply (wp_parameters _ _ _ _ _ _ Hframe Hargs with "Hfn").
    iIntros (ls Hls) "Hargs". have Hlen := Forall2_length _ _ _ Hls.
    destruct ls as [|a [|j [|k [|b [|l [|extra rest]]]]]]; try discriminate.
    have Hcells := Hls. cbn in Hls.
    repeat match goal with
    | H : Forall2 has_layout_loc (_ :: _) (_ :: _) |- _ => inversion_clear H
    end.
    iDestruct "Hargs" as "(Ha & Hj & Hk & Hb & Hl & _)".
    write_equal_go. wps_bind.
    iApply (wp_load_call write [("obj", PtrOp); ("index", IntOp i64); ("ch", IntOp u32)]
      [a; j; k] [val_of_loc p; iv; cv] with "[$Ha $Hj $Hk]").
    - by repeat constructor.
    - check_arguments.
    - done.
    - iIntros "(Ha & Hj & Hk & _)".
      iApply (wp_wand with "Hrun"). iIntros (v) "[[%Hv Hrun]|[%Hv Hresult]]";
        iApply (wps_if _ _ _ _ _ _ _ _ Hv); write_equal_go.
      + write_equal_go. wps_bind.
        iApply (wp_load_call equal [("obj", PtrOp); ("str", PtrOp); ("size", IntOp i64)]
          [a; b; l] [val_of_loc p; val_of_loc q; nv] with "[$Ha $Hb $Hl]").
        * by repeat constructor.
        * check_arguments.
        * done.
        * iIntros "(Ha & Hb & Hl & _)". iApply (wp_wand with "Hrun").
          iIntros (r) "Hresult". iApply wps_return. iFrame "Hresult".
          by iApply (forget_args _ _ _ Hcells Hargs with "[$Ha $Hj $Hk $Hb $Hl]").
      + wps_bind. iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|].
        iNext. iApply wps_return. iFrame "Hresult".
        by iApply (forget_args _ _ _ Hcells Hargs with "[$Ha $Hj $Hk $Hb $Hl]").
  Qed.
End Body.
