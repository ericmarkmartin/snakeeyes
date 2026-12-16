From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Unary Binary Stack WithTemporary.
Local Open Scope string_scope.

(* Shared client shape. The handles passed to the first and second
   calls are independent. Only the temporary is tested and released. *)
Definition next_temporary (make invoke drop : loc): function := {|
  f_args := [
    ("receiver", void*);
    ("value", void*)
  ];
  f_local_vars := [
    ("result", void*);
    ("temporary", void*)
  ];
  f_init := "#0";
  f_code := (
    <[ "#0" :=
      "temporary" <-{ PtrOp }
        Call (make) [@{expr} use{PtrOp} ("receiver") ] ;
      if{PtrOp, Some "#1"}: use{PtrOp} ("temporary")
      then
      Goto "#2"
      else
      Goto "#3"
    ]> $
    <[ "#1" :=
      Return (NULL)
    ]> $
    <[ "#2" :=
      "result" <-{ PtrOp }
        Call (invoke) [@{expr} use{PtrOp} ("value") ] ;
      expr: (Call (drop) [@{expr} use{PtrOp} ("temporary") ]) ;
      Return (use{PtrOp} ("result"))
    ]> $
    <[ "#3" :=
      Goto "#1"
    ]> $∅
  )%E
|}.

Section Temporary.
  Context `{!refinedcG Σ}.

  Lemma wp_next_temporary client make invoke drop p q Φ :
    fntbl_entry client (next_temporary make invoke drop) -∗
    WP call_ptr make p {{ temporary_steps (λ _, call_ptr invoke q) drop Φ }} -∗
    WP call_pair client p q {{ Φ }}.
  Proof.
    iIntros "Hfn Hstart".
    iApply (wp_call (val_of_loc client) [val_of_loc p; val_of_loc q] with "Hfn").
    - apply val_to_of_loc.
    - do 2 (constructor; first apply val_of_loc_n_length). constructor.
    - iNext. iIntros (params ls Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (v rest ->) "[Hv Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (c tail ->) "[Hc Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|s ? t1 ? Hs H1]; subst.
      inversion H1 as [|b ? t2 ? Hb H2]; subst. inversion H2; subst.
      simpl. iDestruct "Hargs" as "(Hs & Hb & _)".
      iExists (λ r, (s ↦|void*| ∗ b ↦|void*| ∗ v ↦|void*| ∗ c ↦|void*| ∗ Φ r)%I).
      iSplitL "Hs Hb Hv Hc Hstart"; last first.
      { iIntros (r) "(Hs & Hb & Hv & Hc & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer with "Hs"); first done. iIntros "Hs".
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iApply (wps_choose_pointer (λ _, call_ptr invoke q) drop Φ with "Hc H"). iSplit.
      + iIntros "Hc Hnull".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iFrame "Hs Hb Hv Hc". iApply "Hnull". iPureIntro. apply val_to_of_loc.
      + iIntros (h Hc) "Hc Hnext".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_call_pointer with "Hb"); first done. iIntros "Hb".
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iApply (wp_wand with "Hnext"). iIntros (r) "Hsaved".
        iApply (wps_save_pointer drop Φ _ _ _ _ _ _ Hc with "Hc Hv Hsaved").
        iIntros "Hc Hv Hpost". by iFrame.
  Qed.
End Temporary.
