From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Binary Stack.
From SnakeEyes.CPython Require Import GCNewCode TypeCode TypeModuleCode.

Local Open Scope string_scope.

Record search_env := SearchEnv {
  find_size : loc;
  find_tuple_size : loc;
  find_def : loc;
  find_heap : loc;
  find_order : loc
}.

Definition search_body env :=
  impl_get_module_by_def (find_tuple_size env) (find_def env) (find_heap env) (find_order env).

Record search_frame := SearchFrame {
  find_type_arg : loc;
  find_def_arg : loc;
  find_i : loc;
  find_res : loc;
  find_own_ht : loc;
  find_module_var : loc;
  find_mro : loc;
  find_super : loc;
  find_ht : loc;
  find_n : loc;
  find_own_module : loc
}.

Definition search_blocks env f :=
  subst_stmt [("type", val_of_loc (find_type_arg f)); ("def", val_of_loc (find_def_arg f));
    ("i", val_of_loc (find_i f)); ("res", val_of_loc (find_res f));
    ("own_ht", val_of_loc (find_own_ht f)); ("module", val_of_loc (find_module_var f));
    ("mro", val_of_loc (find_mro f)); ("super", val_of_loc (find_super f));
    ("ht", val_of_loc (find_ht f)); ("n", val_of_loc (find_n f));
    ("own_module", val_of_loc (find_own_module f))]
    <$> f_code (search_body env).

Ltac search_jump :=
  iApply wps_goto;
    [rewrite /search_blocks lookup_fmap; cbn [search_body impl_get_module_by_def f_code];
     repeat (rewrite lookup_insert_ne; last by discriminate); rewrite lookup_insert; done
    |iNext]; rewrite /subst_stmt /subst_l /subst /=.

Record loop_layout f : Prop := LoopLayout {
  find_def_layout : has_layout_loc (find_def_arg f) void*;
  find_res_layout : has_layout_loc (find_res f) void*;
  find_mro_layout : has_layout_loc (find_mro f) void*;
  find_i_layout : has_layout_loc (find_i f) (it_layout ssize_t);
  find_n_layout : has_layout_loc (find_n f) (it_layout ssize_t)
}.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition search_helpers env :=
    (fntbl_entry (find_size env) impl_Py_SIZE ∗
     fntbl_entry (find_tuple_size env) (impl_PyTuple_GET_SIZE (find_size env)) ∗
     fntbl_entry (find_def env) impl__PyModule_GetDef ∗
     fntbl_entry (find_heap env) impl__PyType_HasFeature ∗
     fntbl_entry (find_order env) impl_lookup_tp_mro)%I.

  Definition search_temps f :=
    (find_super f ↦|void*| ∗ find_ht f ↦|void*| ∗ find_module_var f ↦|void*|)%I.

  Definition search_space f :=
    (find_res f ↦|void*| ∗ find_mro f ↦|void*| ∗
      find_i f ↦|it_layout ssize_t| ∗ find_n f ↦|it_layout ssize_t| ∗ search_temps f)%I.

  Definition search_post f (Φ : val -> iProp Σ) r :=
    (find_type_arg f ↦|void*| ∗ find_def_arg f ↦|void*| ∗
      find_own_ht f ↦|void*| ∗ find_own_module f ↦|void*| ∗ search_space f ∗ Φ r)%I.

  Lemma wp_search_frame api env h def Φ :
    fntbl_entry api (search_body env) -∗
    (∀ f, ⌜has_layout_loc (find_type_arg f) void*⌝ -∗ ⌜has_layout_loc (find_def_arg f) void*⌝ -∗
      find_type_arg f ↦ val_of_loc h -∗ find_def_arg f ↦ val_of_loc def -∗
      find_own_ht f ↦|void*| -∗ find_own_module f ↦|void*| -∗ search_space f -∗
      WPs Goto "#0" {{ search_blocks env f, search_post f Φ }}) -∗
    WP call_pair api h def {{ Φ }}.
  Proof.
    iIntros "Hfn Hnext".
    iApply (wp_call (val_of_loc api) [val_of_loc h; val_of_loc def] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? tail ? Ha Htail]; subst.
      inversion Htail as [|b ? rest ? Hb Hrest]; subst. inversion Hrest; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|i [|r [|oh [|m [|o [|s [|ht [|n [|om [|? ?]]]]]]]]]]; try discriminate.
      simpl. iDestruct "Hargs" as "(Ha & Hb & _)".
      iDestruct "Hlocals" as "(Hi & Hr & Hoh & Hm & Ho & Hs & Hht & Hn & Hom & _)".
      set f := SearchFrame a b i r oh m o s ht n om. iExists (search_post f Φ). iSplitL.
      + iApply ("Hnext" $! f with "[//] [//] Ha Hb Hoh Hom [Hi Hr Hm Ho Hs Hht Hn]").
        by rewrite /search_space /search_temps /f /=; iFrame.
      + iIntros (v) "(Ha & Hb & Hoh & Hom & (Hr & Ho & Hi & Hn & Hs & Hht & Hm) & Hpost)".
        rewrite /f /=. by iFrame.
  Qed.
End Frame.
