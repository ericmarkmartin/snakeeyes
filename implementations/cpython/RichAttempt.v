From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Result Effects Calls.
From SnakeEyes.CAPI Require Import Reference.
From SnakeEyes.CPython Require Import RichFrame RichModel RichTypes RichProbe RichInvoke
  RichResult RichDispatchCode.

Local Open Scope string_scope.

Section Phase.
  Context `{!refinedcG Σ} {W O E : Type}.
  Variable model : comparison_model W O E.
  Variable slots : rich_slots W O E.
  Variable runtime : W -> option E -> iProp Σ.
  Variable receiver owned : loc -> O -> iProp Σ.
  Variable env : rich_symbols.

  Definition rd_answer p q x y (action : api_result O E -> W -> Prop) v : iProp Σ :=
    (receiver p x ∗ receiver q y ∗ object_post runtime owned action v)%I.

  Definition rd_calls : iProp Σ :=
    (rd_swap_access runtime env ∗ rd_callbacks slots runtime receiver owned ∗
     rd_singleton model runtime owned env ∗ rd_drop_spec model slots runtime owned env)%I.

  Definition rd_entries : iProp Σ :=
    (fntbl_entry (rd_type env) impl_Py_TYPE ∗ rd_slot_fields slots runtime receiver ∗ rd_calls)%I.

  Local Notation pair := (rd_pair runtime receiver).
  Local Notation lookup := (rd_lookup slots).
  Local Notation run := (rd_run model).
  Local Notation attempt := (rd_try model).

  Lemma rd_called s fn op x y w out mid result after :
    rich_agreement model slots -> lookup w (rd_select s x y) = Some fn ->
    rd_action slots s fn op x y w out mid ->
    rd_reply model slots out mid result after -> attempt op x y s w result after.
  Proof.
    intros [_ Hrefines] Hfn Hinvoke Hresult. apply Hrefines.
    rewrite /rd_attempt Hfn. by exists out, mid.
  Qed.

  Lemma wps_rd_later s rest f p q op x y w mid label :
    attempt op x y s w (Returned None) mid ->
    WPs Goto label {{ rd_blocks env f, rd_post f (rd_answer p q x y (run op x y rest mid)) }} -∗
    WPs Goto label {{ rd_blocks env f,
      rd_post f (rd_answer p q x y (run op x y (rd_reverse s :: rest) w)) }}.
  Proof.
    iIntros (Hdecline) "Htail". iApply (wps_wand with "Htail").
    iIntros (v) "($ & $ & $ & Hout)".
    iDestruct "Hout" as (out after Hnext) "Hresult". iExists out, after.
    iFrame. iPureIntro. by eapply rd_later.
  Qed.

  Lemma wps_rd_apply s rest f t p q i seen fn op x y w :
    rich_agreement model slots -> rd_layout f ->
    val_to_Z i i32 = Some (comparison_code op) ->
    lookup w (rd_select s x y) = Some fn ->
    rd_calls -∗ rd_armed f t p q i seen fn -∗ pair p q x y w -∗
    (∀ after, rd_idle f t p q i (rd_seen s seen) -∗ pair p q x y after -∗
      WPs Goto (rd_next s) {{ rd_blocks env f,
        rd_post f (rd_answer p q x y (run op x y rest after)) }}) -∗
    WPs Goto (rd_hit s) {{ rd_blocks env f,
      rd_post f (rd_answer p q x y (run op x y (rd_reverse s :: rest) w)) }}.
  Proof.
    iIntros (Hagree Hl Hi Hfn) "(#Hswap & #Hcallbacks & #Hsingleton & #Hdrop) Harmed HP Hnext".
    iApply (wps_rd_hit _ _ _ _ _ _ _ _ _ _ Hl with "Harmed"). iIntros "Harmed".
    rewrite /rd_call_stmt. wps_bind.
    iApply (wp_rd_invoke slots runtime receiver owned env s f t p q i (rd_seen s seen)
      fn op x y w _ Hl Hi Hfn with "Hswap Hcallbacks Harmed HP").
    iIntros (v) "(Hargs & Hr & Hcheck & Hf) Hp Hq Hout".
    iDestruct "Hout" as (out mid Hinvoke) "Hresult".
    iApply (wps_rd_result _ _ _ _ _ _ _ _ _ _ _ with "Hsingleton Hdrop Hresult Hr"). iSplit.
    - iIntros (Hreply) "Hresult Hr".
      have Htry := rd_called _ _ _ _ _ _ _ _ _ _ Hagree Hfn Hinvoke Hreply.
      iPoseProof (rd_close f t p q i op (rd_seen s seen) Hl Hi
        with "[$Hargs $Hr $Hcheck $Hf]") as "Hstack".
      iFrame "Hstack Hp Hq". iExists out, mid. iFrame. iPureIntro.
      destruct out; [by apply rd_done|by apply rd_fail].
    - iIntros (after Hreply) "Hw Hr".
      have Htry := rd_called _ _ _ _ _ _ _ _ _ _ Hagree Hfn Hinvoke Hreply.
      iApply (wps_rd_later _ _ _ _ _ _ _ _ _ _ _ Htry).
      by iApply ("Hnext" with "[$Hargs $Hr $Hcheck $Hf] [$Hp $Hq $Hw]").
  Qed.

  (* For the two ordinary sites, a missing slot is a pure decline.
     The special early reverse probe commits to an order only on hit. *)
  Lemma wps_rd_try s rest f t p q i seen op x y w :
    rd_seen s seen = seen -> rich_agreement model slots -> rd_layout f ->
    val_to_Z i i32 = Some (comparison_code op) ->
    rd_entries -∗ rd_idle f t p q i seen -∗ pair p q x y w -∗
    (∀ after, rd_idle f t p q i seen -∗ pair p q x y after -∗
      WPs Goto (rd_next s) {{ rd_blocks env f,
        rd_post f (rd_answer p q x y (run op x y rest after)) }}) -∗
    WPs Goto (rd_load s) {{ rd_blocks env f,
      rd_post f (rd_answer p q x y (run op x y (rd_reverse s :: rest) w)) }}.
  Proof.
    iIntros (Hs Hagree Hl Hi) "(#Htype & #Hslots & #Hcalls) Hstack HP Hnext".
    iApply (wps_rd_probe _ _ _ env s _ _ _ _ _ _ _ _ _ _ Hl with "Htype Hslots Hstack HP").
    iIntros "Hloaded HP". destruct (lookup w (rd_select s x y)) as [fn|] eqn:Hfn.
    - iApply (wps_rd_apply _ _ _ _ _ _ _ _ _ _ _ _ _ Hagree Hl Hi Hfn with "Hcalls Hloaded HP").
      by rewrite Hs.
    - have Htry : attempt op x y s w (Returned None) w.
      { apply (rd_refines _ _ Hagree). by rewrite /rd_attempt Hfn. }
      iApply (wps_rd_later _ _ _ _ _ _ _ _ _ _ _ Htry). by iApply ("Hnext" with "Hloaded HP").
  Qed.
End Phase.
