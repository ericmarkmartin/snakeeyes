From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Indexed SnapshotIndex.
From SnakeEyes.Iris Require Import Contract Temporary SnapshotIndex.
From SnakeEyes.CAPI Require Import Unary Stack Reference Binding ObjectCall Indexed Ssize
  Array WithTemporary.
Local Open Scope string_scope.

Definition index_temporary (make get drop : loc) : function := {|
  f_args := [("receiver", void*); ("index", it_layout ssize_t)];
  f_local_vars := [("result", void*); ("temporary", void*)];
  f_init := "#0";
  f_code := (
    <[ "#0" :=
      "temporary" <-{ PtrOp } Call (make) [@{expr} use{PtrOp} ("receiver") ] ;
      if{PtrOp, Some "#1"}: use{PtrOp} ("temporary")
      then Goto "#2" else Goto "#3"
    ]> $
    <[ "#1" := Return (NULL) ]> $
    <[ "#2" :=
      "result" <-{ PtrOp } Call (get) [@{expr} use{PtrOp} ("temporary");
                                               use{IntOp ssize_t} ("index") ] ;
      expr: (Call (drop) [@{expr} use{PtrOp} ("temporary") ]) ;
      Return (use{PtrOp} ("result"))
    ]> $
    <[ "#3" := Goto "#1" ]> $∅
  )%E
|}.

Section Client.
  Context `{!refinedcG Σ}.

  Lemma wp_index_temporary client make get drop p i n Φ :
    val_to_Z i ssize_t = Some n ->
    fntbl_entry client (index_temporary make get drop) -∗
    WP call_ptr make p {{ temporary_steps (λ h, call_index get h i) drop Φ }} -∗
    WP call_index client p i {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hstart". have Hv := val_to_Z_length _ _ _ Hi.
    iApply (wp_call (val_of_loc client) [val_of_loc p; i] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length. constructor; [exact Hv|constructor].
    - iNext. iIntros (params ls Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (v rest ->) "[Hv Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (c tail ->) "[Hc Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|s ? t1 ? Hs H1]; subst.
      inversion H1 as [|b ? t2 ? Hb H2]; subst. inversion H2; subst.
      simpl. iDestruct "Hargs" as "(Hs & Hb & _)".
      iExists (λ r, (s ↦|void*| ∗ b ↦|it_layout ssize_t| ∗ v ↦|void*| ∗ c ↦|void*| ∗ Φ r)%I).
      iSplitL "Hs Hb Hv Hc Hstart"; last first.
      { iIntros (r) "(Hs & Hb & Hv & Hc & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer with "Hs"); first done. iIntros "Hs".
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iApply (wps_choose_pointer (λ h, call_index get h i) drop Φ with "Hc H"). iSplit.
      + iIntros "Hc Hnull".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_return.
        iDestruct (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
        iFrame "Hs Hb Hv Hc". iApply "Hnull". iPureIntro. apply val_to_of_loc.
      + iIntros (h Hc) "Hc Hget".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
        iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
        iDestruct (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
        iApply (wp_wand with "Hget"). iIntros (r) "Hsaved".
        iApply (wps_save_pointer drop Φ _ _ _ _ _ _ Hc with "Hc Hv Hsaved").
        iIntros "Hc Hv Hpost". by iFrame.
  Qed.
End Client.

Section Contract.
  Context `{!refinedcG Σ} {W O E A : Type}.
  Variable table : array_model W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : loc -> A -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable live : W -> O -> Prop.
  Variable address : W -> O -> loc.
  Variable first : A -> effect W O E.
  Variable release : O -> option E -> W -> W -> Prop.

  Lemma wp_temporary_index client make get drop p input i n w :
    val_to_Z i ssize_t = Some n -> available table first input n w ->
    fntbl_entry client (index_temporary make get drop) -∗
    unary_spec runtime argument first (object_binding owned (call_ptr make)) -∗
    array_read_spec table runtime receiver owned live address ListStrong get -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    argument p input -∗ runtime w None -∗
    WP call_index client p i {{ v, argument p input ∗ object_post runtime owned
      (temporary_index table first release input n w) v }}.
  Proof.
    iIntros (Hi Hready) "Hfn Hmake Hget Hdrop Hloan Hp Hw".
    iEval (rewrite array_read_spec_equiv) in "Hget".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_indexed table runtime argument receiver owned index_value pointer_value
      wp_if_precond live address first release (projected_binding (call_ptr make) id)
      (projected_binding (array_read_call get) id)
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p input i n w Hi Hready with "Hmake Hget Hdrop Hloan Hp Hw") as "H".
    iPoseProof (wp_index_temporary client make get drop p i n
      (index_post table runtime argument owned pointer_value first release p input n w)
      Hi with "Hfn H") as "H".
    iApply (wp_wand with "H"). iIntros (v) "[$ H]". by rewrite object_post_equiv.
  Qed.
End Contract.
