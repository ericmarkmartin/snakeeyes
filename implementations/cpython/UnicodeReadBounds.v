From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Indexed Text.
From SnakeEyes.CAPI Require Import Indexed.
From SnakeEyes.CPython Require Import ContainerCode Payload FeatureSizes IndexBounds
  UnicodeFetch UnicodeReadFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Bounds.
  Context `{!refinedcG Σ}.
  Implicit Types (Φ : val -> iProp Σ).

  Definition char_checks e :=
    (fntbl_entry (cr_type e) impl_Py_TYPE ∗
     fntbl_entry (cr_feature e) impl_PyType_HasFeature ∗
     fntbl_entry (cr_length e) impl_PyUnicode_GET_LENGTH)%I.

  Definition char_shape p s :=
    (has_feature p 28 ∗ unicode_length p (character_count s))%I.

  (* Like tuple access, the Unicode check tests the signed index against
     zero before it evaluates the call for the upper bound. Only the
     length reader differs. A negative index never counts from the end. *)
  Lemma wp_char_checked e api p iv i s Φ :
    val_to_Z iv i64 = Some i ->
    fntbl_entry api (char_read_body e) -∗ char_checks e -∗ char_shape p s -∗
    (∀ f, ⌜crf_layout f⌝ -∗ crf_args f p iv -∗ crf_locals f -∗ char_shape p s -∗
      WPs Goto (if at_index s i is Some _ then "#2" else "#3")
        {{ char_blocks e f, crf_post f p iv Φ }}) -∗
    WP call_index api p iv {{ Φ }}.
  Proof.
    iIntros (Hi) "#Hfn (#Htype & #Htest & #Hsize) [Hfeature Hlen] Hnext".
    iApply (wp_char_frame _ _ _ _ _ _ Hi with "Hfn"). iIntros (f [Ha Hj]) "[Ha Hj] Hlocals".
    iPoseProof (read_lacks_feature _ _ 28 p _ ltac:(done) ltac:(done) ltac:(done) Ha
      with "Htype Htest") as "#Hcheck".
    read_jump. wps_bind. iApply ("Hcheck" with "[$Ha $Hfeature]").
    iIntros (v Hv) "[Ha Hfeature]". iApply (wps_if _ _ _ _ _ _ _ _ Hv).
    read_jump. read_jump.
    iPoseProof (read_PyUnicode_GET_LENGTH _ p (character_count s) with "Hsize") as "#Hread".
    iPoseProof (read_bounds_with _ TuplePayload NULL_loc _ _ _ _ _ _ _ Ha Hj Hi
      (Nat2Z.is_nonneg _) with "Hread []") as "#Hbounds"; first done.
    wps_bind. iApply ("Hbounds" with "[$Hj $Ha $Hlen]").
    iIntros (z Hz) "(Hj & Ha & Hlen)". iApply (wps_if _ _ _ _ _ _ _ _ Hz).
    iSpecialize ("Hnext" $! f with "[] [$Ha $Hj] Hlocals [$Hfeature $Hlen]"); first done.
    have Hnone := at_index_none s i.
    destruct (at_index s i) as [c|] eqn:Hc.
    - have Hhit : in_range i (character_count s) = true.
      { rewrite /character_count. destruct (in_range i (Z.of_nat (length s))); naive_solver. }
      rewrite Hhit. by read_jump.
    - have Hmiss : in_range i (character_count s) = false by apply Hnone.
      by rewrite Hmiss.
  Qed.

  (* Return the shape before invoking the error setter. This lets the
     setter borrow the receiver's resources if it can reenter Python. *)
  Theorem wp_char_miss e api p iv i s Φ :
    val_to_Z iv i64 = Some i -> at_index s i = None ->
    fntbl_entry api (char_read_body e) -∗ char_checks e -∗ char_shape p s -∗
    (char_shape p s -∗ WP char_read_error e {{ _, Φ read_sentinel }}) -∗
    WP call_index api p iv {{ Φ }}.
  Proof.
    iIntros (Hi Hmiss) "Hfn Hchecks Hshape Herror".
    iApply (wp_char_checked _ _ _ _ _ _ _ Hi with "Hfn Hchecks Hshape").
    iIntros (f _) "Hargs Hlocals Hshape". rewrite Hmiss. read_jump.
    wps_bind. rewrite /AddrOf. iApply (wp_wand with "(Herror Hshape)"). iIntros (v) "HΦ".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. iApply wps_return. by iFrame.
  Qed.
End Bounds.
