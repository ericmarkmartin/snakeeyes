From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import Fields ListNewCode.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Record list_new_env := ListNewEnv {
  ln_type : loc;
  ln_file : loc;
  ln_error : loc;
  ln_calloc : loc;
  ln_dec : loc;
  ln_set_size : loc;
  ln_bad : loc;
  ln_gc_new : loc;
  ln_track : loc;
  ln_ref : loc;
  ln_pool : loc;
  ln_lists : loc;
  ln_thread : loc;
  ln_tls : loc
}.

Definition list_new_body e :=
  impl_PyList_New (ln_type e) (ln_file e) (ln_error e) (ln_calloc e) (ln_dec e)
    (ln_set_size e) (ln_bad e) (ln_gc_new e) (ln_track e) (ln_ref e) (ln_pool e).

Record list_new_frame := ListNewFrame { ln_size : loc; ln_op : loc; ln_free : loc }.

Definition list_new_blocks e f :=
  subst_stmt [("size", val_of_loc (ln_size f)); ("op", val_of_loc (ln_op f));
              ("list_freelist", val_of_loc (ln_free f))] <$> f_code (list_new_body e).

Ltac list_new_jump :=
  iApply wps_goto;
    [rewrite /list_new_blocks lookup_fmap /list_new_body; cbn [impl_PyList_New f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition list_new_post f (Φ : val -> iProp Σ) v :=
    (ln_size f ↦|it_layout i64| ∗ ln_op f ↦|void*| ∗ ln_free f ↦|void*| ∗ Φ v)%I.

  Lemma wp_list_new_frame e api iv n Φ :
    val_to_Z iv i64 = Some n ->
    fntbl_entry api (list_new_body e) -∗
    (∀ f, ⌜has_layout_loc (ln_size f) (it_layout i64)⌝ -∗
      ln_size f ↦ iv -∗ ln_op f ↦|void*| -∗ ln_free f ↦|void*| -∗
      WPs Goto "#0" {{ list_new_blocks e f, list_new_post f Φ }}) -∗
    WP Call (Val api) [Val iv] {{ Φ }}.
  Proof.
    iIntros (Hiv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [iv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [exact (val_to_Z_length _ _ _ Hiv)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|b [|c [|? ?]]]; try discriminate.
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst. inversion Htail; subst. simpl.
      iDestruct "Hargs" as "[Ha _]". iDestruct "Hlocals" as "(Hb & Hc & _)".
      set f := ListNewFrame a b c. iExists (list_new_post f Φ). iSplitL.
      + by iApply ("Hbody" $! f with "[] Ha Hb Hc").
      + iIntros (v) "(Ha & Hb & Hc & HΦ)". by iFrame.
  Qed.

  Lemma wps_list_new_return e f iv n v Φ :
    has_layout_loc (ln_size f) (it_layout i64) -> val_to_Z iv i64 = Some n ->
    ln_size f ↦ iv -∗ ln_op f ↦|void*| -∗ ln_free f ↦|void*| -∗ Φ v -∗
    WPs Return (Val v) {{ list_new_blocks e f, list_new_post f Φ }}.
  Proof.
    iIntros (Ha Hiv) "Ha Hb Hc HΦ". iApply wps_return.
    iPoseProof (forget_int _ _ _ _ Ha Hiv with "Ha") as "Ha". by iFrame.
  Qed.
End Frame.
