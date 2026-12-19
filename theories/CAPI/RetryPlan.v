From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack StackArgs Forward ArgumentPlan
  OptionalObject PointerWrite.

Local Open Scope string_scope.
Local Open Scope list_scope.

(* The first error is exposed to the caller before the argument edit.
   Both calls reload their parameters from the same frame. The cells
   behind those pointers may now hold different objects. *)
Record plan := Plan {
  arguments : list operand;
  previous : nat;
  array : nat;
  source : nat;
  position : Z
}.

Definition retry_blocks d (api take : loc) (ls : list loc) (temp : loc) : gmap label stmt :=
  let slot i := Val (default NULL_loc (ls !! i)) in
  let call := Call (Val api) (expression ls <$> arguments d) in
  (<["#0" := Val temp <-{PtrOp} call;
      if{PtrOp, Some "#1"}: use{PtrOp} (Val temp) then Goto "#2" else Goto "#3"
   ]> $ <["#1" := !{PtrOp} (slot (previous d)) <-{PtrOp} Call (Val take) [];
      (!{PtrOp} (slot (array d))) at_offset{void*, PtrOp, IntOp i32}
        (i2v (position d) i32) <-{PtrOp} use{PtrOp} (slot (source d));
      Return call
   ]> $ <["#2" := Return (use{PtrOp} (Val temp))
   ]> $ <["#3" := Goto "#1"]> $∅)%E.

Definition retries params d local fn api take :=
  one_local params local (void*) fn (retry_blocks d api take).

Definition selects (params : list parameter) (vs : list val) (i : nat) p :=
  (∃ name,params !! i = Some (name,PtrOp)) ∧ vs !! i = Some (val_of_loc p).

Definition valid d params vs p base key :=
  Forall2 well_typed vs params ∧ Forall (checked_at params) (arguments d) ∧
  selects params vs (previous d) p ∧ selects params vs (array d) base ∧
  selects params vs (source d) key ∧
  val_to_Z (i2v (position d) i32) i32 = Some (position d).

Section Retry.
  Context `{!refinedcG Σ}.
  Variable d : plan.
  Variable api take p base key : loc.
  Variable vs : list val.
  Local Notation invocation := (Call (Val api) (Val <$> (argument vs <$> arguments d))).

  Definition branch (Φ : val -> iProp Σ) v : iProp Σ :=
    ((pointer_test v true ∗ Φ v) ∨
     (pointer_test v false ∗ WP Call (Val take) [] {{ err,
       writes p err (writes (base offset{void*}ₗ position d) (val_of_loc key)
         (WP invocation {{ Φ }})) }}))%I.

  Variable params : list parameter.
  Variable ls : list loc.
  Hypothesis layout : Forall2 has_layout_loc ls (stack_arg <$> params).*2.
  Local Notation frame := ([∗ list] l;v ∈ ls;vs,l ↦ v)%I.
  Local Notation slots := ([∗ list] l;a ∈ ls;(stack_arg <$> params),l ↦|a.2|)%I.
  Local Notation planned := (Call (Val api) (expression ls <$> arguments d)).
  Local Notation at_slot i := (Val (default NULL_loc (ls !! i))).
  Local Notation error := (Call (Val take) []).
  Local Notation index := (base offset{void*}ₗ position d).

  Lemma wps_retry (Φ : val -> iProp Σ) (keep : iProp Σ) blocks :
    valid d params vs p base key ->
    frame -∗ keep -∗ WP error {{ err,writes p err
      (writes index (val_of_loc key) (WP invocation {{ Φ }})) }} -∗
    WPs (!{PtrOp} (at_slot (previous d)) <-{PtrOp} error;
      (!{PtrOp} (at_slot (array d))) at_offset{void*, PtrOp, IntOp i32}
        (i2v (position d) i32) <-{PtrOp} use{PtrOp} (at_slot (source d));
      Return planned) {{ blocks,λ r,slots ∗ keep ∗ Φ r }}.
  Proof.
    iIntros ((Hvs & Hplan & [[prev Hprev] Hp] & [[dest Hd] Hb] & [[src Hsrc] Hkey] & Ho))
      "Hargs Hkeep Htake".
    set second := planned. wps_bind. iApply (wp_wand with "Htake"). iIntros (v) "Hput".
    iApply (wps_through params ls vs layout _ _ _ _ _ _ _ _ Hprev Hp with "Hargs Hput").
    iIntros "Hargs Hput".
    iApply (wps_indexed params ls vs layout _ _ _ _ _ _ _ _ _ _ _ _ _ Hd Hb Hsrc Hkey Ho
      with "Hargs Hput").
    iIntros "Hargs Hapi". wps_bind.
    iApply (wp_planned_call params ls vs layout Hvs api (arguments d) _ Hplan with "Hargs").
    iIntros "Hargs". iApply (wp_wand with "Hapi"). iIntros (v') "Hr".
    iApply wps_return. iFrame "Hkeep Hr". by iApply (forget_args _ _ _ layout Hvs with "Hargs").
  Qed.
End Retry.

Theorem wp_retry `{!refinedcG Σ} params d local fn api take client vs p base key
    (Φ : val -> iProp Σ) :
  retries params d local fn api take -> valid d params vs p base key ->
  fntbl_entry client fn -∗
  WP Call (Val api) (Val <$> (argument vs <$> arguments d))
    {{ branch d api take p base key vs Φ }} -∗
  WP Call (Val client) (Val <$> vs) {{ Φ }}.
Proof.
  iIntros (Hbody Hvalid) "Hfn Hcall". destruct Hvalid as (Hvs & Hplan & Hslots).
  iApply (wp_args_local _ _ _ _ _ _ _ _ Hbody Hvs with "Hfn").
  iIntros (ls tmp Hlayout) "Hargs Htmp".
  unfold retry_blocks. set invocation := Call (Val api) (expression ls <$> arguments d).
  iApply wps_goto. { reflexivity. } iNext. wps_bind.
  iApply (wp_planned_call params ls vs Hlayout Hvs api (arguments d) _ Hplan with "Hargs").
  iIntros "Hargs". iApply (wp_wand with "Hcall"). iIntros (v) "H".
  iDestruct (pointer_choice with "H") as (ptr Hv) "[Ht H]".
  have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
  have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
  iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Htmp").
  iIntros (Htmp) "Htmp". wps_bind.
  iApply (wp_deref with "Htmp"); [by right|apply val_to_of_loc|done|done|].
  iNext. iIntros (st) "Htmp". rewrite Hcast.
  iApply (wps_if_ptr with "Ht"); first done.
  iDestruct "H" as "[[%Hnz H]|[-> H]]".
  - rewrite bool_decide_true; last by intros ->.
    iApply wps_goto. { reflexivity. } iNext. wps_bind.
    iApply (wp_deref with "Htmp"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st') "Htmp". rewrite Hcast.
    iApply wps_return. iFrame "H".
    iSplitL "Hargs"; first by iApply (forget_args _ _ _ Hlayout Hvs with "Hargs").
    by iExists v; iFrame.
  - rewrite bool_decide_false; last by intros H; apply H.
    iApply wps_goto. { reflexivity. } iNext.
    iApply wps_goto. { reflexivity. } iNext.
    iApply (wps_retry d api take p base key vs params ls Hlayout Φ
      (tmp ↦|void*|)%I _ with "Hargs [Htmp] H").
    + exact (conj Hvs (conj Hplan Hslots)).
    + by iExists v; iFrame.
Qed.
