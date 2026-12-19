From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Forward Stack StackArgs OptionalObject.

Local Open Scope string_scope.
Local Open Scope list_scope.

(* Save the result, test it, and inspect the exception indicator only
   on NULL. The three terminal statements can use the saved pointer.
   The initial call accepts an arbitrary typed argument list. *)
Definition branch_blocks params ls (tmp api probe : loc)
    (hit failed missed : loc -> stmt) : gmap label stmt :=
  (<["#0" := Val tmp <-{PtrOp} Call (Val api) (zip_with load_arg params ls);
      if{PtrOp, Some "#1"}: use{PtrOp} (Val tmp) then Goto "#5" else Goto "#6"
   ]> $ <["#1" :=
      if{PtrOp, Some "#2"}: Call (Val probe) [] then Goto "#3" else Goto "#4"
   ]> $ <["#2" := missed tmp
   ]> $ <["#3" := failed tmp
   ]> $ <["#4" := Goto "#2"
   ]> $ <["#5" := hit tmp
   ]> $ <["#6" := Goto "#1"]> $∅)%E.

Definition branches params local fn api probe hit failed missed :=
  one_local params local (void*) fn
    (λ ls tmp,branch_blocks params ls tmp api probe hit failed missed).

Section Call.
  Context `{!refinedcG Σ}.

  Definition choices (probe : loc) (yes error absent : val -> iProp Σ) v :=
    ((pointer_test v true ∗ yes v) ∨
     (pointer_test v false ∗ WP Call (Val probe) [] {{ flag,
       (pointer_test flag true ∗ error v) ∨ (pointer_test flag false ∗ absent v) }}))%I.

  Definition terminal (next : loc -> stmt) (condition Φ : val -> iProp Σ) :=
    ∀ (blocks : gmap label stmt) (tmp : loc) (v : val) (args : iProp Σ),
      has_layout_loc tmp void* -> has_layout_val v void* -> mem_cast_id v PtrOp ->
      args -∗ tmp ↦ v -∗ condition v -∗
      WPs next tmp {{ blocks, λ r,args ∗ tmp ↦|void*| ∗ Φ r }}.

  Theorem wp_branches params local fn api probe hit failed missed client vs
      (yes error absent Φ : val -> iProp Σ) :
    branches params local fn api probe hit failed missed -> Forall2 well_typed vs params ->
    terminal hit yes Φ -> terminal failed error Φ -> terminal missed absent Φ ->
    fntbl_entry client fn -∗
    WP Call (Val api) (Val <$> vs) {{ choices probe yes error absent }} -∗
    WP Call (Val client) (Val <$> vs) {{ Φ }}.
  Proof.
    iIntros (Hbody Hvs Hy He Hm) "Hfn H".
    iApply (wp_args_local _ _ _ _ _ _ _ _ Hbody Hvs with "Hfn").
    iIntros (ls tmp Hlayout) "Hargs Htmp".
    unfold branch_blocks. set call := Call (Val api) (zip_with load_arg params ls).
    iApply wps_goto. { reflexivity. } iNext.
    wps_bind. iApply (wp_load_call api params ls vs _ Hlayout Hvs with "Hargs").
    iIntros "Hargs". iDestruct (forget_args _ _ _ Hlayout Hvs with "Hargs") as "Hargs".
    iApply (wp_wand with "H"). iIntros (v) "H".
    iDestruct (pointer_choice with "H") as (p Hv) "[Ht H]".
    have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
    have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
    iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Htmp").
    iIntros (Htmp) "Htmp". wps_bind.
    iApply (wp_deref with "Htmp"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st) "Htmp". rewrite Hcast.
    iApply (wps_if_ptr with "Ht"); first done.
    iDestruct "H" as "[[%Hnz H]|[-> H]]".
    - rewrite bool_decide_true; last by intros ->.
      iApply wps_goto. { reflexivity. } iNext.
      by iApply (Hy _ tmp v _ Htmp Hwidth Hcast with "Hargs Htmp H").
    - rewrite bool_decide_false; last by intros H; apply H.
      iApply wps_goto. { reflexivity. } iNext.
      iApply wps_goto. { reflexivity. } iNext.
      wps_bind. iApply (wp_wand with "H"). iIntros (flag) "H".
      iDestruct (pointer_choice with "H") as (q Hq) "[Htest H]".
      iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[%Hnz H]|[-> H]]".
      + rewrite bool_decide_true; last by intros ->.
        iApply wps_goto. { reflexivity. } iNext.
        by iApply (He _ tmp v _ Htmp Hwidth Hcast with "Hargs Htmp H").
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { reflexivity. } iNext.
        iApply wps_goto. { reflexivity. } iNext.
        by iApply (Hm _ tmp v _ Htmp Hwidth Hcast with "Hargs Htmp H").
  Qed.
End Call.
