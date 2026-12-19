From caesium Require Import proofmode.
From SnakeEyes.Iris Require Import Contract OptionalStatus.
From SnakeEyes.CAPI Require Import Forward Stack StackArgs Binding OptionalObject OptionalBranches.

Local Open Scope string_scope.
Local Open Scope list_scope.

(* A single pointer local across an arbitrary typed call. The status
   tests the returned pointer, then the exception indicator on NULL. *)
Definition status_hit (release tmp : loc) : stmt :=
  (expr: Call (Val release) [@{expr} use{PtrOp} (Val tmp)]; Return (i2v 1 i32))%E.
Definition status_error (_ : loc) : stmt := Return (UnOp NegOp (IntOp i32) (i2v 1 i32)).
Definition status_miss (_ : loc) : stmt := Return (i2v 0 i32).

Definition status_blocks params ls tmp api release probe :=
  branch_blocks params ls tmp api probe (status_hit release) status_error status_miss.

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
    intros Hbody Hvs.
    apply (wp_branches params local fn api probe (status_hit release) status_error status_miss
      client vs (λ v,run (drop_call release) v (λ _,Φ (i2v 1 i32)))
      (λ _,Φ (i2v (-1) i32)) (λ _,Φ (i2v 0 i32)) Φ Hbody Hvs).
    - iIntros (blocks tmp v args Htmp Hwidth Hcast) "Hargs Htmp H".
      rewrite /status_hit. wps_bind. iApply wp_call_bind. iApply @wp_value. simpl.
      iApply (wp_deref with "Htmp"); [by right|apply val_to_of_loc|done|done|].
      iNext. iIntros (st) "Htmp". rewrite Hcast.
      iApply (wp_wand with "H"). iIntros (ignored) "H".
      iApply wps_exprs. iApply step_fupd_intro => //. iModIntro.
      iApply wps_return. iFrame "Hargs H". by iExists v; iFrame.
    - iIntros (blocks tmp v args Htmp Hwidth Hcast) "Hargs Htmp H".
      rewrite /status_error. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext.
      iApply wps_return. iFrame "Hargs H". by iExists v; iFrame.
    - iIntros (blocks tmp v args Htmp Hwidth Hcast) "Hargs Htmp H".
      iApply wps_return. iFrame "Hargs H". by iExists v; iFrame.
  Qed.
End Call.
