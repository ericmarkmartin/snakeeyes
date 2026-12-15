From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Search.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import SequenceCheck SearchFrame IterSearchFrame IterSearchCounter.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition scan_branch (observation : option bool) :=
  match observation with Some true => "#18" | Some false => "#11" | None => "#5" end.

Definition scan_reject op why :=
  match why with
  | Absent => "#6"
  | SearchOverflow => match op with Count => "#30" | _ => "#28" end
  end.

Section Advance.
  Context `{!refinedcG Σ}.

  (* Each observation drives one decision of the pure search machine.
     Its continuation receives exactly the local slots needed at the
     loop head, at normal exit or to report one of the three errors. *)
  Definition scan_resume env mode f op d Φ : iProp Σ :=
    match d with
    | Continue k => (scan_counter f op k -∗ WPs Goto "#3" {{scan_blocks env mode f, Φ}})%I
    | Answer r => (∀ v, ⌜val_to_Z v i64 = Some r⌝ -∗ closed_counter f -∗ sc_n f ↦ v -∗
        WPs Goto "Done" {{scan_blocks env mode f, Φ}})%I
    | Reject why => (closed_counter f -∗ sc_n f ↦|it_layout i64| -∗
        WPs Goto (scan_reject op why) {{scan_blocks env mode f, Φ}})%I
    end.

  Lemma wps_scan_continue env mode f Φ :
    WPs Goto "#3" {{ scan_blocks env mode f, Φ }} -∗
    WPs Goto "#12" {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros "Hnext". destruct mode; do 2 (iApply wps_goto; [reflexivity|iNext]); done.
  Qed.

  Lemma wps_keep_count env mode f op n Φ :
    op <> FirstIndex -> scan_layout f ->
    scan_counter f op n -∗ scan_resume env mode f op (Continue n) Φ -∗
    WPs Goto "#11" {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros (Hop (_ & _ & Ho & _)) "(%Hv & Ho & Hrest) Hnext".
    scan_jump mode. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ho (search_opcode_bytes op) with "Ho"). iIntros "Ho".
    iApply (wp_int_eq _ _ _ (search_opcode op) 2); [apply search_opcode_bytes|done|]. iNext.
    rewrite bool_decide_false; last by destruct op.
    iApply (wps_if _ _ _ _ _ _ _ 0); first done.
    scan_jump mode. iApply wps_scan_continue.
    iApply "Hnext". by iFrame.
  Qed.

  Lemma wps_index_word env f n Φ :
    scan_layout f -> 0 <= n ->
    sc_wrapped f ↦ i2v (bool_to_Z (wrap_flag n)) i32 -∗ counter_word f n -∗
    (sc_wrapped f ↦ i2v (bool_to_Z (wrap_flag (n+1))) i32 -∗ counter_word f n -∗
      WPs Goto "#14" {{ scan_blocks env UnsignedIncrement f, Φ }}) -∗
    WPs Goto "#13" {{ scan_blocks env UnsignedIncrement f, Φ }}.
  Proof.
    iIntros ((_ & _ & _ & _ & Hw & _ & Hn & _) Hlo) "Hw Hn Hnext".
    iDestruct "Hn" as (v Hv) "Hn".
    iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hn Hv with "Hn"). iIntros "Hn".
    iApply (wp_int_eq _ _ _ (index_word n) (max_int i64)); [done|done|]. iNext.
    rewrite (update_wrap_flag _ Hlo). iApply wps_if; first apply i2v_bool_Some.
    destruct (bool_decide (index_word n = max_int i64)).
    - iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
      iPoseProof (forget_int _ _ _ _ Hw (i2v_bool_Some (wrap_flag n) i32) with "Hw") as "Hw".
      iApply (wps_store _ _ _ (IntOp i32) with "Hw"); first done. iIntros (_) "Hw".
      iApply ("Hnext" with "Hw"). iExists v. by iFrame.
    - iApply wps_goto; [reflexivity|iNext]. iApply ("Hnext" with "Hw"). iExists v. by iFrame.
  Qed.

  Lemma wps_advance_index env f n Φ :
    scan_layout f ->
    scan_counter f FirstIndex n -∗ scan_resume env UnsignedIncrement f FirstIndex (Continue (n+1)) Φ -∗
    WPs Goto "#11" {{ scan_blocks env UnsignedIncrement f, Φ }}.
  Proof.
    iIntros (Hl) "(%Hv & Ho & Hw & Hn) Hnext".
    have [_ [_ [Ho [_ [_ [_ [Hn _]]]]]]] := Hl.
    have [[Hlo _] _] := Hv.
    iApply wps_goto; [reflexivity|iNext]. rewrite /subst_stmt /subst_l /subst /=.
    wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ho (search_opcode_bytes FirstIndex) with "Ho"). iIntros "Ho".
    iApply (wp_int_eq _ _ _ 2 2); [done|done|]. iNext.
    iApply (wps_if _ _ _ _ _ _ _ 1); first done.
    iApply (wps_index_word _ _ _ _ Hl Hlo with "Hw Hn"). iIntros "Hw Hn".
    iApply (wps_wrap_increment _ _ _ _ Hn with "Hn"). iIntros "Hn".
    iApply wps_scan_continue. iApply "Hnext". iFrame.
    iPureIntro. repeat split; [lia|done|done].
  Qed.

  Lemma scan_counter_valid f op n : scan_counter f op n -∗ ⌜scan_valid op n⌝.
  Proof. by iIntros "(% & _)". Qed.

  Lemma wps_scan_miss env mode f op n Φ :
    search_supported mode op -> scan_layout f ->
    scan_counter f op n -∗
    scan_resume env mode f op (decide_search (max_int i64) op n (Some false)) Φ -∗
    WPs Goto "#11" {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros (Hmode Hl) "Hcounter Hnext". destruct op.
    - iDestruct (scan_counter_valid with "Hcounter") as %[_ Hzero].
      have -> := Hzero eq_refl.
      by iApply (wps_keep_count with "Hcounter Hnext").
    - by iApply (wps_keep_count with "Hcounter Hnext").
    - destruct mode; first done. by iApply (wps_advance_index with "Hcounter Hnext").
  Qed.

  Lemma wps_answer_counter env mode f op n Φ :
    scan_layout f -> n <= max_int i64 ->
    scan_counter f op n -∗ scan_resume env mode f op (Answer n) Φ -∗
    WPs Goto "Done" {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros ((_ & _ & Ho & _ & Hw & _) Hhi) "(%Hv & Ho & Hw & Hn) Hnext".
    iDestruct "Hn" as (v Hword) "Hn".
    have [[Hlo _] _] := Hv. rewrite (index_word_exact n ltac:(lia)) in Hword.
    iApply ("Hnext" with "[] [Ho Hw] Hn"); first done. iSplitL "Ho".
    - by iApply (forget_int _ _ _ _ Ho (search_opcode_bytes op) with "Ho").
    - by iApply (forget_int _ _ _ _ Hw (i2v_bool_Some (wrap_flag n) i32) with "Hw").
  Qed.

  Lemma wps_scan_exhausted env mode f op n Φ :
    scan_layout f ->
    scan_counter f op n -∗
    scan_resume env mode f op (decide_search (max_int i64) op n None) Φ -∗
    WPs Goto "#5" {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros (Hl) "Hcounter Hnext".
    have [_ [_ [Ho _]]] := Hl.
    iDestruct (scan_counter_valid with "Hcounter") as %[[Hlo Hbound] Hzero].
    iDestruct "Hcounter" as "(%Hv & Ho & Hrest)".
    scan_jump mode. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Ho (search_opcode_bytes op) with "Ho"). iIntros "Ho".
    iApply (wp_int_ne _ _ _ (search_opcode op) 2); [apply search_opcode_bytes|done|]. iNext.
    iAssert (scan_counter f op n) with "[Ho Hrest]" as "Hcounter". { by iFrame. }
    destruct op.
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. scan_jump mode.
      have -> := Hzero eq_refl.
      by iApply (wps_answer_counter with "Hcounter Hnext").
    - iApply (wps_if _ _ _ _ _ _ _ 1); first done. scan_jump mode.
      by iApply (wps_answer_counter _ _ _ _ _ _ Hl (Hbound eq_refl) with "Hcounter Hnext").
    - iApply (wps_if _ _ _ _ _ _ _ 0); first done. scan_jump mode.
      iDestruct (close_counter _ _ _ Hl with "Hcounter") as "[Ho Hn]".
      by iApply ("Hnext" with "Ho Hn").
  Qed.
End Advance.
