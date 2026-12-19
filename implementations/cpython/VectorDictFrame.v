From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import VectorFields VectorDispatchFrame PrependCode.

Local Open Scope string_scope.

(* The dict dispatcher uses the public reader for the same vector
   field and the same masked count, fallback and result checker. *)
Record dict_symbols := DictSymbols {
  vk_size : loc; vk_function : loc; vk_unpack : loc; vk_free : loc
}.

Definition vk_body env e := impl__PyObject_VectorcallDictTstate
  (vk_size e) (vk_function e) (vc_fallback env) (vk_unpack e) (vk_free e)
  (vc_count env) (vc_check env).

Definition vk_blocks env e f (extra : loc * loc) :=
  let a := vd_args f in
  subst_stmt [("tstate", val_of_loc (vd_thread f)); ("callable", val_of_loc (va_obj a));
    ("args", val_of_loc (va_array a)); ("nargsf", val_of_loc (va_count a));
    ("kwargs", val_of_loc (va_names a)); ("res", val_of_loc (vd_res f));
    ("nargs", val_of_loc (vd_size f)); ("func", val_of_loc (vd_target f));
    ("newargs", val_of_loc extra.1); ("kwnames", val_of_loc extra.2)]
    <$> f_code (vk_body env e).

Section Frame.
  Context `{!refinedcG Σ}.

  Definition vk_unused (extra : loc * loc) :=
    (extra.1 ↦|void*| ∗ extra.2 ↦|void*|)%I.

  Definition vk_post f extra (Φ : val -> iProp Σ) :=
    vd_post f (λ r, vk_unused extra ∗ Φ r)%I.

  Lemma wp_vk_frame env e api t p args v raw names (Φ : val -> iProp Σ) :
    val_to_Z v u64 = Some raw ->
    fntbl_entry api (vk_body env e) -∗
    (∀ f extra, ⌜vd_layout f⌝ -∗ vd_thread f ↦ val_of_loc t -∗
      va_args (vd_args f) p args v names -∗ vd_locals f -∗
      vk_unused extra -∗
      WPs Goto "#0" {{ vk_blocks env e f extra, vk_post f extra Φ }}) -∗
    WP vector_invoke api t p args v names {{ Φ }}.
  Proof.
    iIntros (Hv) "Hfn Hbody".
    iApply (wp_call (val_of_loc api)
      [val_of_loc t; val_of_loc p; val_of_loc args; v; val_of_loc names] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length).
      constructor; first exact (val_to_Z_length _ _ _ Hv).
      constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst.
      inversion Hcx as [|d ? dx ? Hd Hdx]; subst.
      inversion Hdx as [|k ? ex ? He Hex]; subst. inversion Hex; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|res [|n [|fn [|array [|names' [|? ?]]]]]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & Hd & He & _)".
      iDestruct "Hlocals" as "(Hr & Hn & Hf & Harray & Hnames & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
      iDestruct (heap_mapsto_layout_has_layout with "Hn") as %Hn.
      iDestruct (heap_mapsto_layout_has_layout with "Hf") as %Hf.
      set f := VectorDispatchFrame a (VectorArgsFrame b c d k) res n fn.
      iExists (vk_post f (array,names') Φ). iSplitL.
      + iApply ("Hbody" $! f (array,names') with "[] Ha [$Hb $Hc $Hd $He] [$Hr $Hn $Hf] [$Harray $Hnames]").
        iPureIntro. by repeat split.
      + iIntros (r) "(Ha & (Hb & Hc & Hd & He) & (Hr & Hn & Hf) & (Harray & Hnames) & Hpost)". simpl. by iFrame.
  Qed.
End Frame.
