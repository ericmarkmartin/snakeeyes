From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects TemporaryKey KeyedTemporary.
From SnakeEyes.Iris Require Import Contract Temporary Keyed KeyedTemporary.
From SnakeEyes.CAPI Require Import Unary Binary Stack WithTemporary Reference Binding ObjectCall Keyed.
Local Open Scope string_scope.

Definition with_keyed_temporary_using (source : temporary_source) (make check drop : loc) : function := {|
  f_args := [("receiver", void*); ("value", void*)];
  f_local_vars := [("result", void*); ("temporary", void*)];
  f_init := "#0";
  f_code := (
    <[ "#0" :=
      "temporary" <-{ PtrOp } Call (make) [@{expr} use{PtrOp} ("receiver");
                                                        use{PtrOp} ("value") ] ;
      if{PtrOp, Some "#1"}: use{PtrOp} ("temporary")
      then Goto "#2" else Goto "#3"
    ]> $
    <[ "#1" := Return (NULL) ]> $
    <[ "#2" :=
      "result" <-{ PtrOp } Call (check) [@{expr} use{PtrOp} (select_input source "receiver" "temporary");
                                                      use{PtrOp} ("value") ] ;
      expr: (Call (drop) [@{expr} use{PtrOp} ("temporary") ]) ;
      Return (use{PtrOp} ("result"))
    ]> $
    <[ "#3" := Goto "#1" ]> $∅
  )%E
|}.

Definition with_keyed_temporary := with_keyed_temporary_using SavedResult.

Section Client.
  Context `{!refinedcG Σ}.

  Local Lemma wp_selected_pair source check (s b v c p q h : loc) (Φ : val -> iProp Σ) :
    has_layout_loc s void* -> has_layout_loc b void* -> has_layout_loc c void* ->
    s ↦ val_of_loc p -∗ b ↦ val_of_loc q -∗ c ↦ val_of_loc h -∗
    (s ↦|void*| -∗ b ↦|void*| -∗ c ↦ val_of_loc h -∗
      WP call_pair check (select_input source p h) q {{ Φ }}) -∗
    WP Call (Val check) [@{expr} use{PtrOp}
      (subst_l [("receiver", val_of_loc s); ("value", val_of_loc b);
                ("result", val_of_loc v); ("temporary", val_of_loc c)]
        (Var (select_input source "receiver" "temporary"))); use{PtrOp} (Val b) ] {{ Φ }}.
  Proof.
    iIntros (Hs Hb Hc) "Hs Hb Hc Hcall".
    iApply wp_call_bind. iApply @wp_value. simpl.
    destruct source.
    { iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
      iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb".
      iApply ("Hcall" with "[Hs] [Hb] Hc"); by iApply forget_pointer. }
    iApply (wp_ptr_local with "Hs"); first done. iIntros "Hs".
    iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb".
    iApply ("Hcall" with "[Hs] [Hb] Hc"); by iApply forget_pointer.
  Qed.

  Lemma wp_with_keyed_temporary_using source client make check drop p q Φ :
    fntbl_entry client (with_keyed_temporary_using source make check drop) -∗
    WP call_pair make p q {{ temporary_steps (λ h, call_pair check (select_input source p h) q) drop Φ }} -∗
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
      iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_ptr_local with "Hs"); first done. iIntros "Hs".
      iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb".
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iApply (wps_choose_pointer (λ h, call_pair check (select_input source p h) q) drop Φ with "Hc H"). iSplit.
      + iIntros "Hc Hnull".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return.
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
        iFrame "Hs Hb Hv Hc". iApply "Hnull". iPureIntro. apply val_to_of_loc.
      + iIntros (h Hc) "Hc Hcheck".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_selected_pair source check s b v c p q h _ Hs Hb Hc with "Hs Hb Hc").
        iIntros "Hs Hb Hc".
        iApply (wp_wand with "Hcheck"). iIntros (r) "Hsaved".
        iApply (wps_save_pointer drop Φ _ _ _ _ _ _ Hc with "Hc Hv Hsaved").
        iIntros "Hc Hv Hpost". by iFrame.
  Qed.

  Lemma wp_with_keyed_temporary client make check drop p q Φ :
    fntbl_entry client (with_keyed_temporary make check drop) -∗
    WP call_pair make p q {{ temporary_steps (λ h, call_pair check h q) drop Φ }} -∗
    WP call_pair client p q {{ Φ }}.
  Proof. exact (wp_with_keyed_temporary_using SavedResult client make check drop p q Φ). Qed.
End Client.

Section Contract.
  Context `{!refinedcG Σ} {W O E I K : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : loc -> I -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable key : loc -> K -> iProp Σ.
  Variable valid : W -> I -> K -> Prop.
  Variable allowed : W -> O -> K -> Prop.
  Variable first : I -> K -> effect W O E.
  Variable next : O -> K -> effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma wp_keyed_temporary client make use drop p q input k w :
    valid w input k -> ready allowed (λ x, first x k) input k w ->
    fntbl_entry client (with_keyed_temporary make use drop) -∗
    keyed_spec runtime argument key valid first (object_binding owned (key_expr make)) -∗
    keyed_spec runtime receiver key allowed next (object_binding owned (key_expr use)) -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    argument p input -∗ key q k -∗ runtime w None -∗
    WP call_pair client p q {{ v, argument p input ∗ key q k ∗ object_post runtime owned
      (keyed_temporary first next release input k w) v }}.
  Proof.
    iIntros (Hvalid Hready) "Hfn Hmake Huse Hdrop Hloan Hp Hq Hw".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_keyed_temporary runtime argument receiver owned key pointer_value
      wp_if_precond valid allowed first next release (projected_binding (key_expr make) id)
      (projected_binding (key_expr use) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p q input k w Hvalid Hready with "Hmake Huse Hdrop Hloan Hp Hq Hw") as "H".
    iPoseProof (wp_with_keyed_temporary client make use drop p q
      (keyed_post runtime argument owned key pointer_value first next release p q input k w)
      with "Hfn H") as "H".
    iApply (wp_wand with "H"). iIntros (v) "($ & $ & H)". by rewrite object_post_equiv.
  Qed.
End Contract.
