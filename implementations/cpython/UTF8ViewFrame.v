From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack Branch StringBuffers.
From SnakeEyes.CPython Require Import SizeDispatch SequenceCheck ContainerCode Probe
  FeatureSizes IndexedFrame UnicodeInline UTF8ViewCode UTF8ViewRead UTF8ViewSlot UTF8ViewEnsure.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record view_env := ViewEnv {
  ve_type : loc;
  ve_test : loc;
  ve_bad : loc;
  ve_links : view_links;
  ve_ensure : loc;
  ve_fill : loc
}.

Definition view_body e :=
  impl_PyUnicode_AsUTF8AndSize (ve_bad e) (ve_test e)
    (view_pointer (ve_links e)) (view_length (ve_links e)) (ve_type e) (ve_ensure e).

Definition view_blocks e := local_blocks (view_body e) "unicode" "psize".

Section Frame.
  Context `{!refinedcG Σ}.
  Implicit Types (K : loc -> Z -> iProp Σ).

  Definition view_receiver p ok :=
    (∃ t flags, ⌜feature flags (1 ≪ 28) = ok⌝ ∗ object_type p t ∗ type_flags t flags)%I.

  Definition view_checks e :=
    (fntbl_entry (ve_type e) impl_Py_TYPE ∗ fntbl_entry (ve_test e) impl_PyType_HasFeature)%I.

  Definition view_ready p K status :=
    (if bool_decide (status = -1) then K NULL_loc (-1) else
      (∃ k n, view_meta p k n ∗ (view_meta p k n -∗ K k n))%I).

  Definition view_branch e p (ok : bool) K :=
    if ok then (WP call_ptr (ve_ensure e) p {{ view_status (view_ready p K) }})%I
    else (WP Call (Val (ve_bad e)) [] {{ _, K NULL_loc (-1) }})%I.

  Definition view_result q old K (v : val) :=
    (∃ k n, ⌜v = val_of_loc k⌝ ∗ view_written q old n ∗ K k n)%I.

  Lemma wp_view_frame e api p q old ok K :
    fntbl_entry api (view_body e) -∗ view_checks e -∗
    view_receiver p ok -∗ size_out q old None -∗
    (∀ a b, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b void*⌝ -∗
      a ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗
      view_receiver p ok -∗ size_out q old None -∗
      WPs Goto (if ok then "#1" else "#11") {{ view_blocks e a b,
        local_post a b (view_result q old K) }}) -∗
    WP call_pair api p q {{ view_result q old K }}.
  Proof.
    iIntros "Hfn [#Htype #Htest] (%t & %flags & %Hok & Hobj & Hflags) Hslot Hnext".
    iApply (wp_pair_frame _ "unicode" "psize" with "Hfn"); [done|done|].
    iIntros (a b locals Ha Hb) "Ha Hb Hlocals".
    iDestruct (big_sepL2_nil_inv_r with "Hlocals") as %->.
    indexed_jump. wps_bind.
    iPoseProof (read_receiver_type _ _ p t Ha with "Htype") as "#Hget".
    iPoseProof (read_feature_bit _ _ _ t flags 28 ltac:(done) ltac:(done) ltac:(done)
      with "Htest Hget") as "#Hread".
    iApply (flag_negate with "Hread [Ha Hobj Hflags]"); first by iFrame.
    iIntros (v Hv) "([Ha Hobj] & Hflags)". rewrite Hok in Hv.
    iSpecialize ("Hnext" $! a b with "[//] [//] Ha Hb [Hobj Hflags] Hslot").
    { iExists t, flags. by iFrame. }
    rewrite /pair_post /indexed_locals /=.
    destruct ok.
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. indexed_jump.
      iApply (wps_wand with "Hnext"). iIntros (r) "($ & $ & $)".
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iApply (wps_wand with "Hnext"). iIntros (r) "($ & $ & $)".
  Qed.
End Frame.
