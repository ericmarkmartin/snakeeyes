From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Branch Unary.
From SnakeEyes.CPython Require Import FromWideCode FromWideScanFrame
  IntegerCell UnicodeCharCode UnicodeUnit ContainerCode CharKind UnicodeState UnicodeReadHit
  UCS4Header Payload.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record result_links := ResultLinks {
  fr_runtime : loc; fr_length : loc; fr_decref : loc
}.

Definition fr_body e l :=
  impl_unicode_result (fr_runtime l) (fw_data e) (fr_length l)
    (fr_decref l) (fw_kind e) (fw_empty e).

Definition fr_blocks e l (a c k d u j x : loc) :=
  let fn := fr_body e l in
  subst_stmt (zip ((f_args fn).*1 ++ (f_local_vars fn).*1)
    (val_of_loc <$> [a;c;k;d;u;j;x])) <$> f_code fn.

Local Ltac result_jump :=
  iApply wps_goto; [done|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Result.
  Context `{!refinedcG Σ}.

  Definition result_entries e l :=
    (fntbl_entry (fw_result e) (fr_body e l) ∗
     fntbl_entry (fr_length l) impl_PyUnicode_GET_LENGTH ∗
     fntbl_entry (fw_kind e) impl_snakeeyes_unicode_kind)%I.

  Definition fr_post a c k d u j x h (Φ : val -> iProp Σ) v :=
    (a ↦ val_of_loc h ∗ c ↦|it_layout u8| ∗ k ↦|it_layout i32| ∗
     d ↦|void*| ∗ u ↦|void*| ∗ j ↦|it_layout i64| ∗ x ↦|void*| ∗ Φ v)%I.

  Lemma wp_result_frame e l h Φ :
    fntbl_entry (fw_result e) (fr_body e l) -∗
    (∀ a c k d u j x, ⌜has_layout_loc a void*⌝ -∗
      a ↦ val_of_loc h -∗ c ↦|it_layout u8| -∗ k ↦|it_layout i32| -∗
      d ↦|void*| -∗ u ↦|void*| -∗ j ↦|it_layout i64| -∗ x ↦|void*| -∗
      WPs Goto "#0" {{ fr_blocks e l a c k d u j x, fr_post a c k d u j x h Φ }}) -∗
    WP call_ptr (fw_result e) h {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc (fw_result e)) [val_of_loc h] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hcount.
      destruct locals as [|c [|k [|d [|u [|j [|x [|? ?]]]]]]]; try discriminate.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hc & Hk & Hd & Hu & Hj & Hx & _)".
      iExists (fr_post a c k d u j x h Φ). iSplitL; last first.
      { iIntros (v) "(Ha & Hc & Hk & Hd & Hu & Hj & Hx & Hout)".
        iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha". simpl. by iFrame. }
      by iApply ("Hbody" with "[] Ha Hc Hk Hd Hu Hj Hx").
  Qed.

  (* When a decoder excludes the empty and cached Latin-1 cases,
     unicode_result reads only the length and (for singletons) kind.
     In particular the decrement and cache comparison branches require
     no specifications from this caller. *)
  Theorem wp_unicode_result_uncached e l h path width n :
    0 < n -> (n = 1 -> unit_kind width ≠ 1) ->
    result_entries e l -∗ ucs_header h path width n -∗
    WP call_ptr (fw_result e) h {{ v, ⌜v = val_of_loc h⌝ ∗ ucs_header h path width n }}.
  Proof.
    iIntros (Hn Hwidth) "(Hfn & Hlength & Hkind) [Hloc Hlen]".
    iApply (wp_result_frame with "Hfn"). iIntros (a c k d u j x Ha) "Ha Hc Hk Hd Hu Hj Hx".
    result_jump. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
    iApply wp_operand. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply wp_cast_loc; first apply val_to_of_loc. iNext.
    iPoseProof (read_PyUnicode_GET_LENGTH with "Hlength") as "#Hread".
    iApply ("Hread" with "Hlen"). iIntros (v Hv) "Hlen".
    iApply (wps_set_integer _ _ _ _ _ _ _ Hv with "Hj"). iIntros "Hj".
    wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Hj"). iIntros (b Hb) "Hj".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 0 i64) 0); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 0); [done|done|]. iNext. rewrite bool_decide_false; last lia.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done. result_jump. result_jump.
    wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Hj"). iIntros (b' Hb') "Hj".
    iApply wp_right_operand. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wp_int_eq _ _ _ n 1); [done|done|]. iNext.
    iDestruct (forget_integer with "Hj") as "Hj".
    destruct (decide (n = 1)) as [Heq|Hne].
    + rewrite bool_decide_true; last done. iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      result_jump. wps_bind. iApply (wp_call_pointer _ _ _ _ Ha with "Ha"). iIntros "Ha".
      iDestruct "Hloc" as (bits Hbits) "[Hstate Hfields]".
      iPoseProof (wp_kind_state with "Hkind Hstate") as "Hrun".
      iApply (wp_wand with "Hrun"). iIntros (kv) "[%Hkv Hstate]". rewrite Hbits in Hkv.
      iApply (wps_set_integer _ _ _ _ _ _ _ Hkv with "Hk"). iIntros "Hk".
      wps_bind. iApply wp_left_operand. iApply (wp_read_integer with "Hk"). iIntros (z Hz) "Hk".
      iApply (wp_int_eq _ _ _ (unit_kind width) 1); [done|done|]. iNext.
      rewrite bool_decide_false; last exact (Hwidth Heq).
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. result_jump. result_jump.
      wps_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply wps_return. iDestruct (forget_integer with "Hk") as "Hk". iFrame.
      done.
    + rewrite bool_decide_false; last done. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
      result_jump. result_jump. wps_bind. iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
      iApply wps_return. by iFrame.
  Qed.
End Result.
