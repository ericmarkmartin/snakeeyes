From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Length ContainerSize TemporarySize.
From SnakeEyes.Iris Require Import Contract Temporary TemporarySize.
From SnakeEyes.CAPI Require Import Unary Stack Branch Reference Binding ObjectCall Size ContainerSize.
Local Open Scope string_scope.

Definition measure_temporary (make read drop : loc) : function := {|
  f_args := [("receiver", void*)];
  f_local_vars := [("size", it_layout ssize_t); ("temporary", void*)];
  f_init := "#0";
  f_code := (
    <[ "#0" :=
      "temporary" <-{ PtrOp } Call (make) [@{expr} use{PtrOp} ("receiver") ] ;
      if{PtrOp, Some "#1"}: use{PtrOp} ("temporary")
      then Goto "#2" else Goto "#3"
    ]> $
    <[ "#1" :=
      Return (UnOp (CastOp $ IntOp ssize_t) (IntOp i32) (UnOp NegOp (IntOp i32) (i2v 1 i32)))
    ]> $
    <[ "#2" :=
      "size" <-{ IntOp ssize_t } Call (read) [@{expr} use{PtrOp} ("temporary") ] ;
      expr: (Call (drop) [@{expr} use{PtrOp} ("temporary") ]) ;
      Return (use{IntOp ssize_t} ("size"))
    ]> $
    <[ "#3" := Goto "#1" ]> $∅
  )%E
|}.

Section Client.
  Context `{!refinedcG Σ}.

  Definition measured_steps (read drop : loc) (Φ : val -> iProp Σ) z : iProp Σ :=
    (∃ h, ⌜val_to_loc z = Some h⌝ ∗ wp_if_precond h ∗
      ((⌜h = NULL_loc⌝ ∗ Φ (i2v (-1) ssize_t)) ∨
       (⌜h.2 <> 0⌝ ∗ WP call_ptr read h {{ r,
         ⌜∃ n, val_to_Z r ssize_t = Some n⌝ ∗ WP call_ptr drop h {{ _, Φ r }} }})))%I.

  Lemma wp_measure_temporary client make read drop p Φ :
    fntbl_entry client (measure_temporary make read drop) -∗
    WP call_ptr make p {{ measured_steps read drop Φ }} -∗
    WP call_ptr client p {{ Φ }}.
  Proof.
    iIntros "Hfn Hstart".
    iApply (wp_call (val_of_loc client) [val_of_loc p] with "Hfn").
    - apply val_to_of_loc.
    - constructor; [apply val_of_loc_n_length|constructor].
    - iNext. iIntros (params ls Hlayout) "Hargs Hlocals".
      iDestruct (big_sepL2_cons_inv_r with "Hlocals") as (v rest ->) "[Hv Hrest]".
      iDestruct (big_sepL2_cons_inv_r with "Hrest") as (c tail ->) "[Hc Htail]".
      iDestruct (big_sepL2_nil_inv_r with "Htail") as %->.
      inversion Hlayout as [|s ? t1 ? Hs H1]; subst. inversion H1; subst.
      simpl. iDestruct "Hargs" as "[Hs _]".
      iExists (λ r, (s ↦|void*| ∗ v ↦|it_layout ssize_t| ∗ c ↦|void*| ∗ Φ r)%I).
      iSplitL "Hs Hv Hc Hstart"; last first.
      { iIntros (r) "(Hs & Hv & Hc & Hr)". by iFrame. }
      iApply wps_goto. { rewrite lookup_fmap lookup_insert. done. }
      iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
      iApply (wp_call_pointer with "Hs"); first done. iIntros "Hs".
      iDestruct (forget_pointer _ _ Hs with "Hs") as "Hs".
      iApply (wp_wand with "Hstart"). iIntros (z) "H".
      iDestruct "H" as (h Hz) "[Htest H]".
      have Hwidth : has_layout_val z void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id z PtrOp by intros st'; rewrite /mem_cast /= Hz.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
      wps_bind. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|exact Hc|exact Hwidth|].
      iNext. iIntros (st) "Hc". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[-> Hnull]|[%Hnz Hread]]".
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind. iApply wp_operand.
        iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
        iApply (wp_cast_int _ _ (i2v (-1) ssize_t) (-1)); [done|done|]. iNext.
        iApply wps_return. iFrame "Hs Hv Hnull". by iExists z; iFrame.
      + rewrite bool_decide_true; last by intros ->.
        destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
        iApply wps_goto. { rewrite lookup_fmap. reflexivity. }
        iNext. simpl. wps_bind.
        iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
        iApply (wp_wand with "Hread"). iIntros (r) "[%Hr Hdrop]". destruct Hr as [n Hr].
        iApply (wps_store _ _ _ (IntOp ssize_t) with "Hv"); first exact (val_to_Z_length _ _ _ Hr).
        iIntros (Hv) "Hv".
        wps_bind. iApply (wp_call_pointer with "Hc"); first done. iIntros "Hc".
        iDestruct (forget_pointer _ _ Hc with "Hc") as "Hc".
        iApply (wp_wand with "Hdrop"). iIntros (u) "Hpost".
        iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
        wps_bind. iApply (wp_int_local _ _ _ _ _ Hv Hr with "Hv"). iIntros "Hv".
        iApply wps_return. iFrame "Hs Hc Hpost". by iApply (forget_int _ _ _ _ Hv Hr with "Hv").
  Qed.
End Client.

Section Contract.
  Context `{!refinedcG Σ}.
  Context {W O E I : Type}.
  Variable view : container_view W O (max_int ssize_t).
  Variable kind : container_kind.
  Variable runtime : W -> option E -> iProp Σ.
  Variable argument : loc -> I -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable release : O -> option E -> W -> W -> Prop.
  Variable first : I -> effect W O E.

  Definition measured_result p input w v : iProp Σ :=
    (∃ out, ⌜size_encoding v out⌝ ∗
      measured_post view kind runtime argument release first p input w out)%I.

  Lemma wp_measured client make read drop p input w :
    sized view kind (first input) w ->
    fntbl_entry client (measure_temporary make read drop) -∗
    unary_spec runtime argument first (object_binding owned (call_ptr make)) -∗
    container_size_spec view runtime receiver kind read -∗
    decref_spec runtime owned release drop -∗ object_loan receiver owned wp_if_precond -∗
    argument p input -∗ runtime w None -∗
    WP call_ptr client p {{ measured_result p input w }}.
  Proof.
    iIntros (Hready) "Hfn Hmake Hsize Hdrop Hloan Hp Hw".
    iEval (rewrite container_size_spec_equiv) in "Hsize".
    iEval (rewrite decref_spec_equiv) in "Hdrop".
    iPoseProof (run_measured view kind runtime argument receiver owned pointer_value
      wp_if_precond release first (projected_binding (call_ptr make) id)
      (container_binding read) (projected_binding (λ v, Call (Val drop) [Val v]) (λ _, tt))
      p input w Hready with "Hmake Hsize Hdrop Hloan Hp Hw") as "H".
    iApply (wp_measure_temporary with "Hfn").
    iApply (wp_wand with "H"). iIntros (z) "[[%Hnull H]|H]".
    - iExists NULL_loc. iSplit; first done.
      iSplitR; first iApply wp_if_precond_null. iLeft. iSplit; first done.
      iDestruct "H" as (e) "H". iExists (Raised e). by iFrame.
    - iDestruct "H" as (h [Hz Hnz]) "[Htest H]".
      iExists h. iFrame "Htest". iSplit; first done. iRight. iSplit; first done.
      destruct (val_of_to_loc _ _ Hz) as [->|[_ ->]]; last done.
      iApply (wp_wand with "H"). iIntros (r) "H".
      iDestruct "H" as (n Hr) "H".
      iSplit; first by iPureIntro; exists (length_Z n).
      iApply (wp_wand with "H"). iIntros (u) "H". iExists (Returned n). by iFrame.
  Qed.
End Contract.
