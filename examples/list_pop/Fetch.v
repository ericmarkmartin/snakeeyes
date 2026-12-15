From caesium Require Import proofmode.
From SnakeEyes.CAPI Require Import Stack Indexed.
From SnakeEyes.Examples.ListPop Require Import Calls Control Remove.

Local Open Scope string_scope.

(* All input paths converge here with the effective absolute index.
   An unsuccessful strong read bypasses deletion entirely. *)
Lemma wps_fetch `{!refinedcG Σ} get splice size dec p a b c d iv i Φ :
  has_layout_loc a void* -> has_layout_loc b (it_layout ssize_t) ->
  val_to_Z iv ssize_t = Some i ->
  a ↦ val_of_loc p -∗ b ↦ iv -∗ c ↦|void*| -∗ d ↦|it_layout ssize_t| -∗
  get_step splice dec p Φ get i -∗
  WPs Goto "#1" {{ pop_blocks get splice size dec a b c d, pop_stack a b c d Φ }}.
Proof.
  iIntros (Ha Hb Hi) "Ha Hb Hc Hd Hget".
  iApply wps_goto. { rewrite /pop_blocks lookup_fmap. reflexivity. }
  iNext. rewrite /subst_stmt /subst_l /subst /=. wps_bind.
  iApply wp_call_bind. iApply @wp_value. simpl.
  iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
  iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
  iPoseProof ("Hget" $! iv with "[//]") as "H".
  iApply (wp_wand with "H"). iIntros (v) "H". iDestruct "H" as (q Hv) "[Htest H]".
  have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
  have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
  iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
  wps_bind. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|done|done|].
  iNext. iIntros (st) "Hc". rewrite Hcast. iApply (wps_if_ptr with "Htest"); first done.
  iDestruct "H" as "[[-> Hnull]|(%Hnz & %Hstop & Hremove)]".
  - rewrite bool_decide_false; last by intros H; apply H.
    do 2 (iApply wps_goto; [rewrite /pop_blocks lookup_fmap; reflexivity|iNext; simpl]).
    iDestruct (forget_pointer _ _ Ha with "Ha") as "Ha".
    iDestruct (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
    iApply wps_return. iFrame "Ha Hb Hd Hnull". by iExists v; iFrame.
  - rewrite bool_decide_true; last by intros ->.
    destruct (val_of_to_loc _ _ Hv) as [->|[_ ->]]; last done.
    iApply (wps_remove get splice size dec a b c d Φ p q iv i
      with "Ha Hb Hc Hd Hremove"); done.
Qed.
