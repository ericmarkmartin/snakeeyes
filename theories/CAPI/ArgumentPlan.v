From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Forward.

(* A call can select parameters out of order, read a parameter more
   than once and supply literals. The caller retains the original
   stack slots throughout. Typing of the selected loads is checked
   here. The callee's WP governs the resulting argument list. *)
Inductive operand :=
  | Slot (position : nat) (op : op_type)
  | Literal (value : val).

Definition checked_at (params : list parameter) (item : operand) :=
  match item with
  | Slot i op => ∃ name,params !! i = Some (name,op)
  | Literal _ => True
  end.

Definition expression (ls : list loc) item :=
  match item with
  | Slot i op => (use{op} (Val (default NULL_loc (ls !! i))))%E
  | Literal v => Val v
  end.

Definition argument (vs : list val) item :=
  match item with
  | Slot i _ => default VOID (vs !! i)
  | Literal v => v
  end.

Section Plan.
  Context `{!refinedcG Σ}.
  Variable params : list parameter.
  Variable ls : list loc.
  Variable vs : list val.
  Hypothesis layout : Forall2 has_layout_loc ls (stack_arg <$> params).*2.
  Hypothesis typed : Forall2 well_typed vs params.
  Local Notation frame := ([∗ list] l;v ∈ ls;vs,l ↦ v)%I.

  Lemma wp_select item (Φ : val -> iProp Σ) :
    checked_at params item ->
    frame -∗ (frame -∗ Φ (argument vs item)) -∗ WP expression ls item {{ Φ }}.
  Proof.
    iIntros (Hitem) "Hframe H". destruct item as [i op|literal]; last first.
    { iApply @wp_value. by iApply "H". }
    destruct Hitem as [name Hi].
    destruct (Forall2_lookup_r _ _ _ _ _ typed Hi) as (v & Hv & Hwidth & Hcast).
    have Hpos : (stack_arg <$> params).*2 !! i = Some (ot_layout op).
    { by rewrite !list_lookup_fmap Hi. }
    destruct (Forall2_lookup_r _ _ _ _ _ layout Hpos) as (l & Hl & Hloc).
    rewrite /argument /expression Hl Hv /=.
    iDestruct (big_sepL2_lookup_acc _ _ _ _ _ _ Hl Hv with "Hframe") as "[Hslot Hback]".
    iApply (wp_deref with "Hslot"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st) "Hslot". rewrite Hcast. iApply "H". by iApply "Hback".
  Qed.

  Variable api : loc.
  Local Lemma wp_arguments plan prior (Φ : val -> iProp Σ) :
    Forall (checked_at params) plan ->
    frame -∗
    (frame -∗ WP Call (Val api) (Val <$> (prior ++ (argument vs <$> plan))) {{ Φ }}) -∗
    foldr (λ e f, (λ vl, WP e {{ v,f (vl ++ [v]) }}))
      (λ vl, WP Call (Val api) (Val <$> vl) {{ Φ }}) (expression ls <$> plan) prior.
  Proof.
    intros Hplan. revert prior. induction Hplan as [|item rest Hi _ IH].
    - intros prior. rewrite fmap_nil app_nil_r. iIntros "Hargs H". by iApply "H".
    - intros prior. rewrite !fmap_cons /=. iIntros "Hargs H".
      iApply (wp_select item _ Hi with "Hargs"). iIntros "Hargs".
      iApply (IH (prior ++ [argument vs item]) with "Hargs"). iIntros "Hargs".
      rewrite -app_assoc /=. by iApply "H".
  Qed.

  Theorem wp_planned_call plan (Φ : val -> iProp Σ) :
    Forall (checked_at params) plan ->
    frame -∗ (frame -∗ WP Call (Val api) (Val <$> (argument vs <$> plan)) {{ Φ }}) -∗
    WP Call (Val api) (expression ls <$> plan) {{ Φ }}.
  Proof.
    iIntros (Hplan) "Hargs H". iApply wp_call_bind. iApply @wp_value.
    by iApply (wp_arguments plan [] _ Hplan with "Hargs H").
  Qed.
End Plan.
