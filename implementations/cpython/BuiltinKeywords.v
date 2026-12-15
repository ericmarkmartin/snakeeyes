From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Ternary Stack.
From SnakeEyes.CPython Require Import Fields Probe VectorExport BuiltinVectorFrame.

Local Open Scope string_scope.

Section Keywords.
  Context `{!refinedcG Σ}.

  (* No keyword tuple was passed. The right side of && must not call
     PyTuple_GET_SIZE on this null pointer. *)
  Lemma wp_bv_no_keywords env t p :
    fntbl_entry (bv_keywords env) (bv_keywords_body env) -∗
    WP call_three (bv_keywords env) t (val_of_loc p) NULL_loc {{ v,
      ⌜val_to_Z v i32 = Some 0⌝ }}.
  Proof.
    iIntros "Hfn".
    iApply (wp_call (val_of_loc (bv_keywords env))
      [val_of_loc t; val_of_loc p; val_of_loc NULL_loc] with "Hfn").
    - apply val_to_of_loc.
    - do 3 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (args locals Hl) "Hargs Hlocals".
      inversion Hl as [|a ? ax ? Ha Hax]; subst.
      inversion Hax as [|b ? bx ? Hb Hbx]; subst.
      inversion Hbx as [|c ? cx ? Hc Hcx]; subst. inversion Hcx; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|tmp [|? ?]]; try discriminate.
      iDestruct "Hargs" as "(Ha & Hb & Hc & _)". iDestruct "Hlocals" as "[Htmp _]".
      iExists (λ v, (a ↦|void*| ∗ b ↦|void*| ∗ c ↦|void*| ∗ tmp ↦|void*| ∗
                       ⌜val_to_Z v i32 = Some 0⌝)%I). iSplitL.
      + va_jump. wps_bind.
        iPoseProof (read_local c NULL_loc Hc) as "#Hread".
        iPoseProof (flag_function _ _ None with "Hread") as "#Hflag".
        rewrite /LogicalAnd. iApply (flag_branch with "Hflag Hc"). iIntros "Hc".
        iApply @wp_value. iApply (wps_if _ _ _ _ _ _ _ 0); first done.
        va_jump. va_jump. iApply wps_return.
        iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
        iPoseProof (forget_pointer _ _ Hb with "Hb") as "Hb".
        iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc". by iFrame.
      + iIntros (v) "(Ha & Hb & Hc & Htmp & Hpost)". simpl. by iFrame.
  Qed.
End Keywords.
