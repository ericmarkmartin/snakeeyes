From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Stack.
From SnakeEyes.CPython Require Import HashSlotCode GCNewCode MethodDispatch.

Local Open Scope string_scope.

Record lookup_symbols := LookupSymbols {
  ml_lookup : loc;
  ml_decref : loc;
  ml_type : loc;
  ml_feature : loc;
  ml_search : loc
}.

Definition lookup_body env :=
  impl_lookup_maybe_method (ml_decref env) (ml_type env) (ml_feature env) (ml_search env).

Record lookup_frame := LookupFrame {
  ml_self : loc;
  ml_name : loc;
  ml_unbound : loc;
  ml_result : loc;
  ml_old : loc;
  ml_getter : loc;
  ml_dst : loc
}.

Definition lookup_blocks env f :=
  subst_stmt [("self", val_of_loc (ml_self f)); ("attr", val_of_loc (ml_name f));
    ("unbound", val_of_loc (ml_unbound f)); ("res", val_of_loc (ml_result f));
    ("_tmp_old_dst", val_of_loc (ml_old f)); ("f", val_of_loc (ml_getter f));
    ("_tmp_dst_ptr", val_of_loc (ml_dst f))] <$> f_code (lookup_body env).

Ltac lookup_jump :=
  iApply wps_goto; [reflexivity|iNext];
  rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition lookup_code env : iProp Σ :=
    (fntbl_entry (ml_lookup env) (lookup_body env) ∗
     fntbl_entry (ml_type env) HashSlotCode.impl_Py_TYPE ∗
     fntbl_entry (ml_feature env) impl__PyType_HasFeature)%I.

  Definition lookup_temps f : iProp Σ :=
    (ml_getter f ↦|void*| ∗ ml_old f ↦|void*| ∗ ml_dst f ↦|void*|)%I.

  Definition lookup_space f : iProp Σ :=
    (ml_self f ↦|void*| ∗ ml_name f ↦|void*| ∗ ml_unbound f ↦|void*| ∗ lookup_temps f)%I.

  Definition lookup_post f (Φ : val -> iProp Σ) v : iProp Σ :=
    (lookup_space f ∗ ml_result f ↦|void*| ∗ Φ v)%I.

  Lemma wp_lookup_frame env p name u (Φ : val -> iProp Σ) :
    fntbl_entry (ml_lookup env) (lookup_body env) -∗
    (∀ f, ⌜has_layout_loc (ml_self f) void*⌝ -∗ ⌜has_layout_loc (ml_name f) void*⌝ -∗
       ⌜has_layout_loc (ml_unbound f) void*⌝ -∗
       ml_self f ↦ val_of_loc p -∗ ml_name f ↦ val_of_loc name -∗
       ml_unbound f ↦ val_of_loc u -∗ ml_result f ↦|void*| -∗ lookup_temps f -∗
       WPs Goto "#0" {{ lookup_blocks env f, lookup_post f Φ }}) -∗
    WP lookup_method (ml_lookup env) p name u {{ Φ }}.
  Proof.
    iIntros "Hfn Hnext".
    iApply (wp_call (val_of_loc (ml_lookup env))
      [val_of_loc p;val_of_loc name;val_of_loc u] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|]. constructor; [apply val_of_loc_n_length|].
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? xs ? Ha Hxs]; subst.
      inversion Hxs as [|b ? ys ? Hb Hys]; subst.
      inversion Hys as [|c ? zs ? Hc Hzs]; subst. inversion Hzs; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|r [|o [|g [|d [|? ?]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iDestruct "Hlocals" as "(Hr & Ho & Hg & Hd & _)".
      iExists (lookup_post (LookupFrame a b c r o g d) Φ). iSplitL.
      + by iApply ("Hnext" $! (LookupFrame a b c r o g d)
          with "[] [] [] Ha Hb Hc Hr [$Hg $Ho $Hd]").
      + iIntros (v) "((Ha & Hb & Hc & Hg & Ho & Hd) & Hr & Hpost)". simpl. by iFrame.
  Qed.

  Lemma wps_lookup_return env f r Φ :
    has_layout_loc (ml_result f) void* -> lookup_space f -∗ ml_result f ↦ val_of_loc r -∗
    Φ (val_of_loc r) -∗ WPs Goto "#2" {{ lookup_blocks env f, lookup_post f Φ }}.
  Proof.
    iIntros (Hr) "Hspace Hr Hpost". lookup_jump. wps_bind.
    iApply (wp_ptr_local _ _ _ Hr with "Hr"). iIntros "Hr". iApply wps_return.
    iPoseProof (forget_pointer _ _ Hr with "Hr") as "Hr". by iFrame.
  Qed.
End Frame.
