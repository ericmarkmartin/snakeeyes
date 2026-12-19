From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import OptionalAttrCode.

Local Open Scope string_scope.

(* Function addresses compared by PyObject_GetOptionalAttr keep
   function provenance, including on the generic fast path. *)
Record attr_symbols := AttrSymbols {
  oa_attr_error : loc; oa_type_error : loc; oa_format : loc;
  oa_clear : loc; oa_matches : loc; oa_occurred : loc;
  oa_generic : addr; oa_feature : loc; oa_utf8 : loc; oa_type : loc;
  oa_get_dict : loc; oa_module : addr; oa_get_module : loc;
  oa_class : addr; oa_get_class : loc; oa_bad_name : loc
}.

Definition optional_attribute e :=
  impl_PyObject_GetOptionalAttr (oa_attr_error e) (oa_type_error e) (oa_format e)
    (oa_clear e) (oa_matches e) (oa_occurred e) (fn_loc (oa_generic e))
    (oa_feature e) (oa_utf8 e) (oa_type e) (oa_get_dict e) (fn_loc (oa_module e))
    (oa_get_module e) (fn_loc (oa_class e)) (oa_get_class e) (oa_bad_name e).

Record attr_locals := AttrLocals {
  av_receiver : loc; av_name : loc; av_result : loc;
  av_utf8 : loc; av_type : loc; av_suppress : loc
}.

Definition attr_blocks e f :=
  subst_stmt [("v", val_of_loc (av_receiver f)); ("name", val_of_loc (av_name f));
    ("result", val_of_loc (av_result f)); ("name_str", val_of_loc (av_utf8 f));
    ("tp", val_of_loc (av_type f));
    ("supress_missing_attribute_exception", val_of_loc (av_suppress f))]
      <$> f_code (optional_attribute e).

Ltac attr_jump :=
  iApply wps_goto;
    [rewrite /attr_blocks lookup_fmap /optional_attribute;
     cbn [impl_PyObject_GetOptionalAttr f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition attr_scratch f :=
    (av_utf8 f ↦|void*| ∗ av_suppress f ↦|it_layout i32|)%I.

  Definition attr_post f (Φ : val -> iProp Σ) v :=
    (av_receiver f ↦|void*| ∗ av_name f ↦|void*| ∗ av_result f ↦|void*| ∗
     av_type f ↦|void*| ∗ attr_scratch f ∗ Φ v)%I.

  Lemma wp_attr_frame e (api p q slot : loc) Φ :
    fntbl_entry api (optional_attribute e) -∗
    (∀ f, ⌜has_layout_loc (av_receiver f) void*⌝ -∗
      ⌜has_layout_loc (av_name f) void*⌝ -∗ ⌜has_layout_loc (av_result f) void*⌝ -∗
      av_receiver f ↦ val_of_loc p -∗ av_name f ↦ val_of_loc q -∗
      av_result f ↦ val_of_loc slot -∗ av_type f ↦|void*| -∗ attr_scratch f -∗
      WPs Goto "#0" {{ attr_blocks e f, attr_post f Φ }}) -∗
    WP Call (Val api) [Val p; Val q; Val slot] {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p;val_of_loc q;val_of_loc slot] with "Hfn").
    - apply val_to_of_loc.
    - repeat constructor; apply val_of_loc_n_length.
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|s [|t [|m [|? ?]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? last ? Hc Hend]; subst. inversion Hend; subst.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "(Hs & Ht & Hm & _)".
      set f := AttrLocals a b c s t m. iExists (attr_post f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] [] [] Ha Hb Hc Ht [$Hs $Hm]").
      + iIntros (u) "(Ha & Hb & Hc & Ht & [Hs Hm] & HΦ)". subst f. simpl. by iFrame.
  Qed.
End Frame.
