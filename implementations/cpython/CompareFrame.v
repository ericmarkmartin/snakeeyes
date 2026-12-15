From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Calls.
From SnakeEyes.CAPI Require Import Stack.
From SnakeEyes.CPython Require Import CompareCode.

Local Open Scope string_scope.

Record compare_symbols := {
  cmp_context : loc;
  cmp_filename : loc;
  cmp_bad_call : loc;
  cmp_occurred : loc;
  cmp_thread : loc;
  cmp_enter : loc;
  cmp_leave : loc;
  cmp_dispatch : loc
}.

Definition compare_body env :=
  impl_PyObject_RichCompare (cmp_context env) (cmp_filename env)
    (cmp_bad_call env) (cmp_occurred env) (cmp_thread env) (cmp_enter env)
    (cmp_leave env) (cmp_dispatch env).

Record bool_symbols := {
  cb_bool : loc;
  cb_true : loc;
  cb_is_true : loc;
  cb_compare : loc;
  cb_decref : loc;
  cb_is_type : loc;
  cb_get_type : loc
}.

Definition compare_bool_body env :=
  impl_PyObject_RichCompareBool (cb_bool env) (cb_true env) (cb_is_true env)
    (cb_compare env) (cb_decref env) (cb_is_type env).

(* Both exports have the same arguments and result local. Their
   other local is a thread pointer or the integer truth result. *)
Record compare_frame := CompareFrame {
  cf_left : loc;
  cf_right : loc;
  cf_op : loc;
  cf_result : loc;
  cf_extra : loc
}.

Definition cf_layout ly f :=
  has_layout_loc (cf_left f) void* /\ has_layout_loc (cf_right f) void* /\
  has_layout_loc (cf_op f) (it_layout i32) /\ has_layout_loc (cf_result f) void* /\
  has_layout_loc (cf_extra f) ly.

Definition cf_blocks fn (extra : var_name) f :=
  subst_stmt [("v", val_of_loc (cf_left f)); ("w", val_of_loc (cf_right f));
              ("op", val_of_loc (cf_op f)); ("res", val_of_loc (cf_result f));
              (extra, val_of_loc (cf_extra f))] <$> f_code fn.

Definition cmp_blocks env := cf_blocks (compare_body env) "tstate".
Definition cb_blocks env := cf_blocks (compare_bool_body env) "ok".

Ltac compare_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition cf_args f p q i : iProp Σ :=
    (cf_left f ↦ val_of_loc p ∗ cf_right f ↦ val_of_loc q ∗ cf_op f ↦ i)%I.

  Definition cf_post ly f (Φ : val -> iProp Σ) r : iProp Σ :=
    (cf_left f ↦|void*| ∗ cf_right f ↦|void*| ∗ cf_op f ↦|it_layout i32| ∗
     cf_result f ↦|void*| ∗ cf_extra f ↦|ly| ∗ Φ r)%I.

  Lemma wp_compare_frame fn extra ly api p q i op (Φ : val -> iProp Σ) :
    f_args fn = [("v", void*); ("w", void*); ("op", it_layout i32)] ->
    f_local_vars fn = [("res", void*); (extra, ly)] -> f_init fn = "#0" ->
    val_to_Z i i32 = Some (comparison_code op) ->
    fntbl_entry api fn -∗
    (∀ f, ⌜cf_layout ly f⌝ -∗ cf_args f p q i -∗ cf_result f ↦|void*| -∗
      cf_extra f ↦|ly| -∗ WPs Goto "#0" {{ cf_blocks fn extra f, cf_post ly f Φ }}) -∗
    WP Call (Val api) [Val p; Val q; Val i] {{ Φ }}.
  Proof.
    iIntros (Hargs Hlocals Hinit Hi) "Hfn Hbody".
    iApply (wp_call (val_of_loc api) [val_of_loc p; val_of_loc q; i] with "Hfn").
    - apply val_to_of_loc.
    - rewrite Hargs. do 2 (constructor; first apply val_of_loc_n_length).
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - rewrite Hargs Hlocals Hinit. iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst. inversion Hcx; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|res [|e [|? ?]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)".
      iDestruct "Hlocals" as "(Hres & He & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hres") as %Hres.
      iDestruct (heap_mapsto_layout_has_layout with "He") as %He.
      set f := CompareFrame a b c res e.
      iExists (cf_post ly f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] [$Ha $Hb $Hc] Hres He").
        iPureIntro. by repeat split.
      + iIntros (r) "(Ha & Hb & Hc & Hres & He & Hpost)". simpl. by iFrame.
  Qed.
End Frame.
