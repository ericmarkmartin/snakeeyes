From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Search.
From SnakeEyes.CAPI Require Import Stack Branch.
From SnakeEyes.CPython Require Import SearchFrame IterSearchFrame IterSearchCounter IterSearchAdvance.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Decide.
  Context `{!refinedcG Σ}.

  Lemma wps_count_match env mode f n Φ :
    scan_layout f ->
    scan_counter f Count n -∗
    scan_resume env mode f Count (decide_search (max_int i64) Count n (Some true)) Φ -∗
    WPs Goto "#20" {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros (Hl) "(%Hv & Ho & Hw & Hn) Hnext".
    have [_ [_ [_ [_ [_ [_ [Hn _]]]]]]] := Hl.
    have [[Hlo Hbound] _] := Hv. have Hhi := Hbound eq_refl.
    iDestruct "Hn" as (v Hword) "Hn". have Hv' := Hword.
    rewrite (index_word_exact n ltac:(lia)) in Hv'.
    scan_jump mode. wps_bind. iApply wp_left_operand.
    iApply (wp_int_local _ _ _ _ _ Hn Hv' with "Hn"). iIntros "Hn".
    iApply (wp_int_eq _ _ _ n (max_int i64)); [done|done|]. iNext.
    iAssert (counter_word f n) with "[Hn]" as "Hn". { iExists v. by iFrame. }
    cbn [decide_search]. case_bool_decide as Hmax.
    - rewrite (proj2 (Z.ltb_ge n (max_int i64)) ltac:(lia)).
      iApply (wps_if _ _ _ _ _ _ _ 1); first done.
      iDestruct (close_counter f Count n Hl with "[$Ho $Hw $Hn]") as "[Ho Hn]"; first done.
      by iApply ("Hnext" with "Ho Hn").
    - have Hlt : n < max_int i64 by lia.
      rewrite (proj2 (Z.ltb_lt _ _) Hlt).
      iApply (wps_if _ _ _ _ _ _ _ 0); first done. scan_jump mode.
      iApply (wps_count_increment _ _ _ _ _ Hn (conj Hlo Hlt) with "Hn"). iIntros "Hn".
      scan_jump mode.
      iApply (wps_keep_count _ _ _ Count (n+1) _ ltac:(done) Hl with "[Ho Hw Hn] Hnext").
      have Hw : wrap_flag (n+1) = wrap_flag n.
      { rewrite /wrap_flag. repeat case_bool_decide; try done; lia. }
      rewrite /scan_counter Hw. iFrame. iPureIntro. repeat split; try done; lia.
  Qed.

  Lemma wps_index_match env mode f n Φ :
    scan_layout f ->
    scan_counter f FirstIndex n -∗
    scan_resume env mode f FirstIndex (decide_search (max_int i64) FirstIndex n (Some true)) Φ -∗
    WPs Goto "#21" {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros (Hl) "(%Hv & Ho & Hw & Hn) Hnext".
    have [_ [_ [_ [_ [Hw _]]]]] := Hl.
    scan_jump mode. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hw (i2v_bool_Some (wrap_flag n) i32) with "Hw"). iIntros "Hw".
    iAssert (scan_counter f FirstIndex n) with "[Ho Hw Hn]" as "Hcounter". { by iFrame. }
    iApply wps_if; first apply i2v_bool_Some.
    cbn [decide_search]. destruct (wrap_flag n) eqn:Hwrap.
    all: rewrite /wrap_flag ?bool_decide_eq_true ?bool_decide_eq_false in Hwrap.
    - rewrite (proj2 (Z.leb_gt n (max_int i64)) ltac:(lia)).
      iDestruct (close_counter _ _ _ Hl with "Hcounter") as "[Ho Hn]".
      by iApply ("Hnext" with "Ho Hn").
    - have Hin : n <= max_int i64 by lia.
      rewrite (proj2 (Z.leb_le _ _) Hin). scan_jump mode. scan_jump mode.
      by iApply (wps_answer_counter _ _ _ _ _ _ Hl Hin with "Hcounter Hnext").
  Qed.

  Lemma wps_contains_match env mode f n Φ :
    scan_layout f ->
    scan_counter f Contains n -∗ scan_resume env mode f Contains (Answer 1) Φ -∗
    WPs Goto "#22" {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros (Hl) "Hcounter Hnext".
    iDestruct (close_counter _ _ _ Hl with "Hcounter") as "[Ho Hn]".
    scan_jump mode. wps_bind. iApply (wp_cast_int _ _ (i2v 1 i64) 1); [done|done|]. iNext.
    iApply (wps_store _ _ _ (IntOp i64) with "Hn"); first done. iIntros (_) "Hn".
    by iApply ("Hnext" with "[] Ho Hn").
  Qed.

  Definition scan_cases : gmap Z nat :=
    <[1 := 0%nat]> (<[2 := 1%nat]> (<[3 := 2%nat]> ∅)).
  Definition scan_targets := [Goto "#20"; Goto "#21"; Goto "#22"].

  Lemma wps_scan_match env mode f op n Φ :
    scan_layout f ->
    scan_counter f op n -∗
    scan_resume env mode f op (decide_search (max_int i64) op n (Some true)) Φ -∗
    WPs Goto "#18" {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros (Hl) "(%Hv & Ho & Hrest) Hnext".
    have [_ [_ [Ho _]]] := Hl.
    scan_jump mode. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Ho (search_opcode_bytes op) with "Ho"). iIntros "Ho".
    iAssert (scan_counter f op n) with "[Ho Hrest]" as "Hcounter". { by iFrame. }
    iApply (wps_switch _ _ _ _ scan_targets (Goto "#24") scan_cases _ (search_opcode_bytes op)).
    { destruct op; intros i Hi; vm_compute in Hi; injection Hi as <-; by eexists. }
    destruct op.
    - by iApply (wps_contains_match with "Hcounter Hnext").
    - by iApply (wps_count_match with "Hcounter Hnext").
    - by iApply (wps_index_match with "Hcounter Hnext").
  Qed.

  Lemma wps_scan_decide env mode f op n observation Φ :
    search_supported mode op -> scan_layout f ->
    scan_counter f op n -∗
    scan_resume env mode f op (decide_search (max_int i64) op n observation) Φ -∗
    WPs Goto (scan_branch observation) {{ scan_blocks env mode f, Φ }}.
  Proof.
    iIntros (Hmode Hl) "Hcounter Hnext". destruct observation as [[|]|].
    - by iApply (wps_scan_match with "Hcounter Hnext").
    - by iApply (wps_scan_miss with "Hcounter Hnext").
    - by iApply (wps_scan_exhausted with "Hcounter Hnext").
  Qed.
End Decide.
