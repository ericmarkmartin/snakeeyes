From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import PrependCode.

Local Open Scope string_scope.

Record pp_symbols := PrependSymbols {
  pp_no_memory : loc; pp_free : loc; pp_alloc : loc;
  pp_size : loc; pp_invoke : loc; pp_copy : loc
}.

Definition pp_body e := impl__PyObject_Call_Prepend (pp_no_memory e) (pp_free e)
  (pp_alloc e) (pp_size e) (pp_invoke e) (pp_copy e).

Definition pp_call api t p x a k :=
  Call (Val api) [Val (val_of_loc t); Val (val_of_loc p); Val (val_of_loc x);
                  Val (val_of_loc a); Val (val_of_loc k)].

Record pp_frame := PrependFrame {
  pp_thread : loc; pp_callable : loc; pp_self : loc; pp_args : loc; pp_keywords : loc;
  pp_result : loc; pp_count : loc; pp_small : loc; pp_stack : loc
}.

Definition pp_layout f :=
  has_layout_loc (pp_thread f) void* ∧ has_layout_loc (pp_callable f) void* ∧
  has_layout_loc (pp_self f) void* ∧ has_layout_loc (pp_args f) void* ∧
  has_layout_loc (pp_keywords f) void* ∧ has_layout_loc (pp_result f) void* ∧
  has_layout_loc (pp_count f) (it_layout i64) ∧
  has_layout_loc (pp_small f) (mk_array_layout void* 5) ∧
  has_layout_loc (pp_stack f) void*.

Definition pp_blocks e f :=
  subst_stmt [("tstate", val_of_loc (pp_thread f)); ("callable", val_of_loc (pp_callable f));
    ("obj", val_of_loc (pp_self f)); ("args", val_of_loc (pp_args f));
    ("kwargs", val_of_loc (pp_keywords f)); ("result", val_of_loc (pp_result f));
    ("argcount", val_of_loc (pp_count f)); ("small_stack", val_of_loc (pp_small f));
    ("stack", val_of_loc (pp_stack f))] <$> f_code (pp_body e).

Ltac pp_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /=.

Section Frame.
  Context `{!refinedcG Σ}.

  Definition pp_params f t p x a k :=
    (pp_thread f ↦ val_of_loc t ∗ pp_callable f ↦ val_of_loc p ∗
     pp_self f ↦ val_of_loc x ∗ pp_args f ↦ val_of_loc a ∗ pp_keywords f ↦ val_of_loc k)%I.

  Definition pp_vars f :=
    (pp_result f ↦|void*| ∗ pp_count f ↦|it_layout i64| ∗
     pp_small f ↦|mk_array_layout void* 5| ∗ pp_stack f ↦|void*|)%I.

  Definition pp_post f (Φ : val -> iProp Σ) v :=
    ((pp_thread f ↦|void*| ∗ pp_callable f ↦|void*| ∗ pp_self f ↦|void*| ∗
      pp_args f ↦|void*| ∗ pp_keywords f ↦|void*|) ∗ pp_vars f ∗ Φ v)%I.

  Lemma wp_pp_frame e api t p x a k (Φ : val -> iProp Σ) :
    fntbl_entry api (pp_body e) -∗
    (∀ f, ⌜pp_layout f⌝ -∗ pp_params f t p x a k -∗ pp_vars f -∗
      WPs Goto "#0" {{ pp_blocks e f, pp_post f Φ }}) -∗
    WP pp_call api t p x a k {{ Φ }}.
  Proof.
    iIntros "Hfn Hbody".
    iApply (wp_call (val_of_loc api)
      [val_of_loc t; val_of_loc p; val_of_loc x; val_of_loc a; val_of_loc k] with "Hfn").
    - apply val_to_of_loc.
    - do 5 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (params locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|u ? ux ? Hu Hux]; subst.
      inversion Hux as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst.
      inversion Hcx as [|d ? dx ? Hd Hdx]; subst.
      inversion Hdx as [|h ? hx ? Hh Hhx]; subst. inversion Hhx; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|res [|fn [|tuple [|dict [|? ?]]]]]; try discriminate.
      iDestruct "Hargs" as "(Hu & Hb & Hc & Hd & Hh & _)".
      iDestruct "Hlocals" as "(Hr & Hf & Hy & Hz & _)".
      iDestruct (heap_mapsto_layout_has_layout with "Hr") as %Hr.
      iDestruct (heap_mapsto_layout_has_layout with "Hf") as %Hf.
      iDestruct (heap_mapsto_layout_has_layout with "Hy") as %Hy.
      iDestruct (heap_mapsto_layout_has_layout with "Hz") as %Hz.
      set f := PrependFrame u b c d h res fn tuple dict.
      iExists (pp_post f Φ). iSplitL.
      + iApply ("Hbody" $! f with "[] [$Hu $Hb $Hc $Hd $Hh] [$Hr $Hf $Hy $Hz]").
        iPureIntro. by repeat split.
      + iIntros (r) "((Hu & Hb & Hc & Hd & Hh) & (Hr & Hf & Hy & Hz) & Hpost)".
        simpl. by iFrame.
  Qed.
End Frame.
