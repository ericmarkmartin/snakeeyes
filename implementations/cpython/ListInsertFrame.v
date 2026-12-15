From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ternary Ssize.
From SnakeEyes.CPython Require Import ListInsertCode ListTake ListResizeFrame.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition ins_body env e :=
  impl_ins1 (append_filename env) (append_size env) (append_bad env)
    (append_newref env) (resize_api e).

Definition insert_body env ins :=
  impl_PyList_Insert (append_filename env) (append_feature env) (append_type env)
    (append_bad env) ins.

Record insert_frame := InsertFrame {
  ins_self : loc; ins_where : loc; ins_value : loc;
  ins_i : loc; ins_items : loc; ins_n : loc
}.

Definition ins_blocks env e f :=
  subst_stmt [("self", val_of_loc (ins_self f)); ("where", val_of_loc (ins_where f));
    ("v", val_of_loc (ins_value f)); ("i", val_of_loc (ins_i f));
    ("items", val_of_loc (ins_items f)); ("n", val_of_loc (ins_n f))]
      <$> f_code (ins_body env e).

Ltac ins_jump :=
  iApply wps_goto;
    [rewrite /ins_blocks lookup_fmap /ins_body; cbn [impl_ins1 f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition ins_post f (Φ : val -> iProp Σ) v :=
    (ins_self f ↦|void*| ∗ ins_where f ↦|it_layout i64| ∗ ins_value f ↦|void*| ∗
     ins_i f ↦|it_layout i64| ∗ ins_items f ↦|void*| ∗ ins_n f ↦|it_layout i64| ∗ Φ v)%I.

  Lemma wp_ins_frame env e ins p v j q Φ :
    val_to_Z v i64 = Some j -> fntbl_entry ins (ins_body env e) -∗
    (∀ f, ⌜has_layout_loc (ins_self f) void*⌝ -∗ ⌜has_layout_loc (ins_value f) void*⌝ -∗
      ins_self f ↦ val_of_loc p -∗ number (ins_where f) j -∗ ins_value f ↦ val_of_loc q -∗
      ins_i f ↦|it_layout i64| -∗ ins_items f ↦|void*| -∗ ins_n f ↦|it_layout i64| -∗
      WPs Goto "#0" {{ ins_blocks env e f, ins_post f Φ }}) -∗
    WP call_three ins p v q {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc ins) [val_of_loc p; v; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; first exact (val_to_Z_length _ _ _ Hv).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|i [|m [|n [|? ?]]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst.
      inversion Hrest as [|c ? last ? Hc Hend]; subst. inversion Hend; subst. simpl.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "(Hi & Hm & Hn & _)".
      set f := InsertFrame a b c i m n. iExists (ins_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] [] Ha [Hb] Hc Hi Hm Hn"); try done.
        iExists v. by iFrame.
      + iIntros (r) "(Ha & Hb & Hc & Hi & Hm & Hn & HΦ)". by iFrame.
  Qed.
End Frame.
