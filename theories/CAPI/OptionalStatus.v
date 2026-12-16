From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract OptionalStatus.
From SnakeEyes.CAPI Require Import Forward Stack StackArgs Binding OptionalObject.

Local Open Scope string_scope.
Local Open Scope list_scope.

(* A single pointer local across an arbitrary typed call. The status
   tests the returned pointer, then the exception indicator on NULL. *)
Definition status_blocks params ls (tmp api release probe : loc) : gmap label stmt :=
  (<["#0" := Val tmp <-{PtrOp} Call (Val api) (zip_with load_arg params ls);
      if{PtrOp, Some "#1"}: use{PtrOp} (Val tmp) then Goto "#5" else Goto "#6"
   ]> $ <["#1" :=
      if{PtrOp, Some "#2"}: Call (Val probe) [] then Goto "#3" else Goto "#4"
   ]> $ <["#2" := Return (i2v 0 i32)
   ]> $ <["#3" := Return (UnOp NegOp (IntOp i32) (i2v 1 i32))
   ]> $ <["#4" := Goto "#2"
   ]> $ <["#5" :=
      expr: Call (Val release) [@{expr} use{PtrOp} (Val tmp)];
      Return (i2v 1 i32)
   ]> $ <["#6" := Goto "#1"]> $∅)%E.

Definition checks_optional params local fn api release probe :=
  one_local params local (void*) fn
    (λ ls tmp, status_blocks params ls tmp api release probe).

Section Call.
  Context `{!refinedcG Σ}.

  Definition drop_call (api : loc) :=
    projected_binding (λ v : val, Call (Val api) [Val v]) (λ _, tt).

  Definition status_call release probe :=
    classifier pointer_test pointer_test (drop_call release) (indicator_entry probe).

  Definition status_steps release probe (Φ : val -> iProp Σ) v :=
    run (status_call release probe) v (λ z, Φ (i2v z i32)).

  Lemma wp_optional_status params local fn api release probe client vs (Φ : val -> iProp Σ) :
    checks_optional params local fn api release probe -> Forall2 well_typed vs params ->
    fntbl_entry client fn -∗
    WP Call (Val api) (Val <$> vs) {{ status_steps release probe Φ }} -∗
    WP Call (Val client) (Val <$> vs) {{ Φ }}.
  Proof.
    iIntros (Hbody Hvs) "Hfn H".
    iApply (wp_args_local _ _ _ _ _ _ _ _ Hbody Hvs with "Hfn").
    iIntros (ls tmp Hlayout) "Hargs Htmp".
    unfold status_blocks. set call := Call (Val api) (zip_with load_arg params ls).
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
      wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Htmp"); [by right|apply val_to_of_loc|done|done|].
      iNext. iIntros (st') "Htmp". rewrite Hcast.
      iApply (wp_wand with "H"). iIntros (ignored) "H".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      iApply wps_return. iFrame "Hargs H". by iExists v; iFrame.
    - rewrite bool_decide_false; last by intros H; apply H.
      iApply wps_goto. { reflexivity. } iNext.
      iApply wps_goto. { reflexivity. } iNext.
      wps_bind. iApply (wp_wand with "H"). iIntros (flag) "H".
      iDestruct (pointer_choice with "H") as (q Hq) "[Htest H]".
      iApply (wps_if_ptr with "Htest"); first done.
      iDestruct "H" as "[[%Hnz H]|[-> H]]".
      + rewrite bool_decide_true; last by intros ->.
        iApply wps_goto. { reflexivity. } iNext. wps_bind.
        iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
        iApply wps_return. iFrame "Hargs H". by iExists v; iFrame.
      + rewrite bool_decide_false; last by intros H; apply H.
        iApply wps_goto. { reflexivity. } iNext.
        iApply wps_goto. { reflexivity. } iNext.
        iApply wps_return. iFrame "Hargs H". by iExists v; iFrame.
  Qed.
End Call.
