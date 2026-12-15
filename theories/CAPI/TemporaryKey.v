From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects TemporaryKey.
From SnakeEyes.Iris Require Import Contract Temporary Keyed TemporaryKey.
From SnakeEyes.CAPI Require Import Unary Binary Stack TemporaryInt Reference Binding ObjectCall Keyed.
Local Open Scope string_scope.

Definition test_temporary_key (make check drop : loc) : function := {|
  f_args := [("receiver", void*); ("value", void*)];
  f_local_vars := [("result", it_layout i32); ("temporary", void*)];
  f_init := "#0";
  f_code := (
    <[ "#0" :=
      "temporary" <-{ PtrOp } Call (make) [@{expr} use{PtrOp} ("receiver") ] ;
      if{PtrOp, Some "#1"}: use{PtrOp} ("temporary")
      then Goto "#2" else Goto "#3"
    ]> $
    <[ "#1" := Return (UnOp NegOp (IntOp i32) (i2v 1 i32)) ]> $
    <[ "#2" :=
      "result" <-{ IntOp i32 } Call (check) [@{expr} use{PtrOp} ("temporary");
                                                      use{PtrOp} ("value") ] ;
      expr: (Call (drop) [@{expr} use{PtrOp} ("temporary") ]) ;
      Return (use{IntOp i32} ("result"))
    ]> $
    <[ "#3" := Goto "#1" ]> $∅
  )%E
|}.

Section Client.
  Context `{!refinedcG Σ}.

  Lemma wp_temporary_key client make check drop p q Φ :
    fntbl_entry client (test_temporary_key make check drop) -∗
    WP call_ptr make p {{ integer_steps i32 (λ h, call_pair check h q) drop Φ }} -∗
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
      iExists (λ r, (s ↦|void*| ∗ b ↦|void*| ∗ v ↦|it_layout i32| ∗ c ↦|void*| ∗ Φ r)%I).
      iSplitL "Hs Hb Hv Hc Hstart"; last first.
      { iIntros (r) "(Hs & Hb & Hv & Hc & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer with "Hs"); first done. iIntros "Hs".
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iApply (wps_choose_temporary i32 (λ h, call_pair check h q) drop Φ with "Hc H"). iSplit.
      + iIntros "Hc Hnull".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iApply wps_return. by iFrame.
      + iIntros (h Hc) "Hc Hcheck".
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
        iApply (wp_ptr_local with "Hc"); first done. iIntros "Hc".
        iApply (wp_ptr_local with "Hb"); first done. iIntros "Hb".
        iDestruct (forget_pointer _ _ Hb with "Hb") as "Hb".
        iApply (wp_wand with "Hcheck"). iIntros (r) "Hsaved".
        iApply (wps_save_release i32 drop Φ _ _ _ _ _ _ Hc with "Hc Hv Hsaved").
        iIntros "Hc Hv Hpost". by iFrame.
  Qed.
End Client.

Section Contract.
  Context `{!refinedcG Σ}.
  Context {W O E I A K : Type}.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : loc -> I -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable key : loc -> K -> iProp Σ.
  Variable allowed : W -> O -> K -> Prop.
  Variable first : I -> effect W O E.
  Variable next : O -> K -> effect W A E.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable encode : A -> Z.

  Definition tested_result p q input k w v :=
    (∃ out, ⌜val_to_Z v i32 = Some (encode_result encode (-1) out).1⌝ ∗
      tested_post runtime argument key first next release p q input k w out)%I.

  Lemma wp_tested client make check drop p q input k w :
    ready allowed first input k w ->
    fntbl_entry client (test_temporary_key make check drop) -∗
    unary_spec runtime argument first (object_binding owned (call_ptr make)) -∗
    keyed_spec runtime receiver key allowed next (int_binding encode (key_expr check)) -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    argument p input -∗ key q k -∗ runtime w None -∗
    WP call_pair client p q {{ tested_result p q input k w }}.
  Proof.
    iIntros (Hready) "Hfn Hmake Hcheck Hdrop Hloan Hp Hq Hw".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_tested runtime argument receiver owned key pointer_value wp_if_precond
      allowed first next release (projected_binding (call_ptr make) id)
      (int_binding encode (key_expr check))
      (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p q input k w Hready with "Hmake Hcheck Hdrop Hloan Hp Hq Hw") as "H".
    iApply (wp_temporary_key with "Hfn").
    iApply (wp_wand with "H"). iIntros (z) "[[%Hnull H]|H]".
    - iExists NULL_loc. iSplit; first done.
      iSplitR; first iApply wp_if_precond_null. iLeft. iSplit; first done.
      iDestruct "H" as (e) "H". iExists (Raised e). by iFrame.
    - iDestruct "H" as (h [Hz Hnz]) "[Htest H]".
      iExists h. iFrame "Htest". iSplit; first done. iRight. iSplit; first done.
      destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
      iApply (wp_wand with "H"). iIntros (r) "H".
      iDestruct "H" as (out Hr) "H".
      iSplit; first by iPureIntro; eexists.
      iApply (wp_wand with "H"). iIntros (u) "H". iExists out. by iFrame.
  Qed.
End Contract.
