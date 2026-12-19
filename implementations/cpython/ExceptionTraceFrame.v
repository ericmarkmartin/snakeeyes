From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack.
From SnakeEyes.CPython Require Import Fields TypeChecks ExceptionFieldsCode ExceptionFieldCell.

Local Open Scope string_scope.

Record traceback_symbols := TracebackSymbols {
  tb_helper : loc; tb_cast : loc;
  tb_type_error : loc; tb_type : loc; tb_none : loc;
  tb_delete : loc; tb_expected : loc; tb_report : loc;
  tb_dec : loc; tb_check : loc; tb_xdec : loc; tb_new : loc
}.

Definition tb_helper_body e :=
  impl_BaseException_set_tb (tb_type_error e) (tb_type e) (tb_none e)
    (tb_delete e) (tb_expected e) (tb_report e)
    (tb_dec e) (tb_check e) (tb_xdec e) (tb_new e).

Definition tb_call e (p q : loc) :=
  Call (Val (tb_helper e)) [Val p; Val q; Val NULL_loc].

Record traceback_frame := TracebackFrame {
  tb_self : loc; tb_arg : loc; tb_unused : loc; tb_previous : loc;
  tb_saved : loc; tb_dst : loc; tb_op : loc
}.

Definition tb_blocks e f :=
  subst_stmt [("self", val_of_loc (tb_self f)); ("tb", val_of_loc (tb_arg f));
    ("_unused_ignored", val_of_loc (tb_unused f));
    ("_tmp_old_op", val_of_loc (tb_previous f));
    ("_tmp_old_dst", val_of_loc (tb_saved f)); ("_tmp_dst_ptr", val_of_loc (tb_dst f));
    ("_tmp_op_ptr", val_of_loc (tb_op f))] <$> f_code (tb_helper_body e).

Ltac traceback_jump :=
  iApply wps_goto; [reflexivity|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition traceback_entries api e :=
    (fntbl_entry api (impl_PyException_SetTraceback (tb_helper e) (tb_cast e)) ∗
     fntbl_entry (tb_cast e) impl__PyBaseExceptionObject_cast ∗
     fntbl_entry (tb_helper e) (tb_helper_body e))%I.

  Definition tb_clear_temps f := (tb_previous f ↦|void*| ∗ tb_op f ↦|void*|)%I.
  Definition tb_store_temps f := (tb_saved f ↦|void*| ∗ tb_dst f ↦|void*|)%I.
  Definition tb_scratch f :=
    (tb_unused f ↦|void*| ∗ tb_clear_temps f ∗ tb_store_temps f)%I.
  Definition tb_post f (Φ : val -> iProp Σ) v :=
    (tb_self f ↦|void*| ∗ tb_arg f ↦|void*| ∗ tb_scratch f ∗ Φ v)%I.

  Lemma wp_traceback_wrapper api e p q (Φ : val -> iProp Σ) :
    fntbl_entry api (impl_PyException_SetTraceback (tb_helper e) (tb_cast e)) -∗
    fntbl_entry (tb_cast e) impl__PyBaseExceptionObject_cast -∗
    WP tb_call e p q {{ Φ }} -∗ WP call_pair api p q {{ Φ }}.
  Proof.
    iIntros "Hapi Hcast Hrun".
    iApply (wp_type_pair_named "self" "tb" with "Hapi"); [done|done|done|].
    iIntros (a b Ha Hb) "Ha Hb". traceback_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iPoseProof (read_exception_cast _ a p Ha with "Hcast") as "#Hbase".
    iApply ("Hbase" with "Ha"). iIntros "Ha".
    iApply (wp_ptr_local _ _ _ Hb with "Hb"). iIntros "Hb". iApply @wp_value.
    iApply (wp_wand with "Hrun"). iIntros (v) "Hout". iApply wps_return.
    iFrame "Hout". iSplitL "Ha"; by iApply forget_pointer.
  Qed.

  Lemma wp_traceback_frame e p q (Φ : val -> iProp Σ) :
    fntbl_entry (tb_helper e) (tb_helper_body e) -∗
    (∀ f, ⌜has_layout_loc (tb_self f) void*⌝ -∗ ⌜has_layout_loc (tb_arg f) void*⌝ -∗
      tb_self f ↦ val_of_loc p -∗ tb_arg f ↦ val_of_loc q -∗ tb_scratch f -∗
      WPs Goto "#0" {{ tb_blocks e f, tb_post f Φ }}) -∗
    WP tb_call e p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc (tb_helper e))
      [val_of_loc p; val_of_loc q; val_of_loc NULL_loc] with "Hfn").
    - apply val_to_of_loc.
    - repeat constructor; apply val_of_loc_n_length.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? rest ? Ha Hrest]; subst.
      inversion Hrest as [|b ? tail ? Hb Htail]; subst.
      inversion Htail as [|u ? last ? Hu Hlast]; subst. inversion Hlast; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|prev [|old [|dst [|op [|? ?]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hu & _)".
      iDestruct "Hlocals" as "(Hp & Ho & Hd & Ht & _)".
      iPoseProof (forget_pointer _ _ Hu with "Hu") as "Hu".
      iExists (tb_post (TracebackFrame a b u prev old dst op) Φ). iSplitL.
      + by iApply ("Hbody" $! (TracebackFrame a b u prev old dst op)
          with "[] [] Ha Hb [$Hu $Hp $Ht $Ho $Hd]").
      + iIntros (v) "(Ha & Hb & (Hu & (Hp & Ht) & (Ho & Hd)) & Hpost)". simpl. by iFrame.
  Qed.
End Frame.
