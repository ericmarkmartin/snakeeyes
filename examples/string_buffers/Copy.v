From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Stack Ssize Unary Indexed Ternary Branch StringBuffers.
From SnakeEyes.Examples.StringBuffers Require Import Code.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Definition copy_blocks view new dec (a b r n c s : loc) :=
  subst_stmt [("input",val_of_loc a); ("length",val_of_loc b);
    ("result",val_of_loc r); ("size",val_of_loc n); ("copy",val_of_loc c); ("data",val_of_loc s)] <$>
    f_code (impl_client_copy_first view new dec).

Ltac copy_jump :=
  iApply wps_goto; [reflexivity|iNext]; rewrite /subst_stmt /subst_l /subst /AddrOf /=.

Section Copy.
  Context `{!refinedcG Σ}.
  Implicit Types (Err R : iProp Σ) (Φ : val -> iProp Σ).

  Lemma read_loan_wand k data ptr (P Q : iProp Σ) :
    read_loan k data ptr P -∗ (P -∗ Q) -∗ read_loan k data ptr Q.
  Proof.
    iIntros "[$ (%q & %bs & %frac & %Hdata & Hbytes & Hrestore)] Hnext".
    iExists q, bs, frac. iFrame "Hbytes". iSplit; first done.
    iIntros "Hbytes". by iApply ("Hnext" with "(Hrestore Hbytes)").
  Qed.

  Definition copy_stack a b r n c s Φ v :=
    (a ↦|void*| ∗ b ↦|it_layout i64| ∗ r ↦|it_layout i32| ∗ n ↦|it_layout i64| ∗
      c ↦|void*| ∗ s ↦|void*| ∗ Φ v)%I.

  Lemma wp_copy_frame client view new dec src iv i Φ :
    val_to_Z iv i64 = Some i ->
    fntbl_entry client (impl_client_copy_first view new dec) -∗
    (∀ a b r n c s, ⌜has_layout_loc a void*⌝ -∗ ⌜has_layout_loc b (it_layout i64)⌝ -∗
      a ↦ val_of_loc src -∗ b ↦ iv -∗ r ↦|it_layout i32| -∗ n ↦|it_layout i64| -∗
      c ↦|void*| -∗ s ↦|void*| -∗
      WPs Goto "#0" {{ copy_blocks view new dec a b r n c s, copy_stack a b r n c s Φ }}) -∗
    WP call_index client src iv {{ Φ }}.
  Proof.
    iIntros (Hi) "Hfn Hbody".
    iApply (wp_call (val_of_loc client) [val_of_loc src; iv] with "Hfn").
    - apply val_to_of_loc.
    - constructor; first apply val_of_loc_n_length.
      constructor; [exact (val_to_Z_length _ _ _ Hi)|constructor].
    - iNext. iIntros (args locals Hlayout) "Hargs Hlocals".
      inversion Hlayout as [|a ? first ? Ha Hfirst]; subst.
      inversion Hfirst as [|b ? rest ? Hb Hend]; subst. inversion Hend; subst.
      iDestruct (big_sepL2_length with "Hlocals") as %Hlen.
      destruct locals as [|r [|n [|c [|s [|? ?]]]]]; try discriminate. simpl.
      iDestruct "Hargs" as "(Ha & Hb & _)". iDestruct "Hlocals" as "(Hr & Hn & Hc & Hs & _)".
      iExists (copy_stack a b r n c s Φ). iSplitL.
      + iApply ("Hbody" with "[] [] Ha Hb Hr Hn Hc Hs"); done.
      + iIntros (v) "(Ha & Hb & Hr & Hn & Hc & Hs & Hv)". by iFrame.
  Qed.

  Definition copy_result (data : text) Err R v :=
    ((⌜val_to_Z v i32 = Some (-1)⌝ ∗ Err) ∨ (⌜val_to_Z v i32 = Some (hd 0 data)⌝ ∗ R))%I.

  (* The strong reference stays live throughout the byte load. The
     continuation to release it is obtained by closing the read loan. *)
  Definition copy_view view dec p data R :=
    (∀ s n old saved, pointer_out s (Some old) None -∗ size_out n (Some saved) None -∗
      WP call_three view p (val_of_loc s) n {{ v, ⌜val_to_Z v i32 = Some 0⌝ ∗
        size_out n (Some saved) (Some (character_count data)) ∗
        ∃ k ptr, pointer_out s (Some old) (Some ptr) ∗
          read_loan k data ptr (WP call_ptr dec p {{ _, R }}) }})%I.

  Definition copy_new view dec data Err R v :=
    ((⌜val_to_loc v = Some NULL_loc⌝ ∗ Err) ∨
      (∃ p, ⌜v = val_of_loc p ∧ p ≠ NULL_loc⌝ ∗ wp_if_precond p ∗ copy_view view dec p data R))%I.

  Lemma wp_copy_byte s old ptr k data R Φ :
    pointer_out s (Some old) (Some ptr) -∗ read_loan k data ptr R -∗
    (∀ v, ⌜val_to_Z v i32 = Some (hd 0 data)⌝ -∗ s ↦|void*| -∗ R -∗ Φ v) -∗
    WP (UnOp (CastOp (IntOp i32)) (IntOp u8)
      (use{IntOp u8} (UnOp (CastOp PtrOp) PtrOp (!{PtrOp} (Val s)))))%E {{ Φ }}.
  Proof.
    iIntros "[%Hslot Hptr] Hloan Hnext". destruct Hslot as [Hs Hptr].
    iDestruct (read_first with "Hloan") as (b q [Hv Hfirst]) "[Hb Hclose]".
    iApply wp_operand. wp_bind.
    iApply (wp_deref with "Hptr"); [by right|apply val_to_of_loc|done|done|].
    iNext. iIntros (st) "Hptr".
    have Hcast : mem_cast_id ptr PtrOp by intros st'; rewrite /mem_cast /= Hv.
    rewrite Hcast. wp_bind. iApply (wp_cast_loc _ _ k); first done. iNext.
    iApply (wp_deref with "Hb"); [by right|exact Hv|by apply has_layout_loc_1|done|].
    iNext. iIntros (st') "Hb".
    have Hbyte : val_to_Z [MByte b None] u8 = Some (byte_val b) by done.
    have Hrange : byte_val b ∈ i32 by change (-2147483648 ≤ byte_val b ≤ 2147483647);
      have Hlim := byte_constr b; change (-1 < byte_val b < 256) in Hlim; lia.
    destruct (val_of_Z_is_Some (val_to_byte_prov [MByte b None]) _ _ Hrange) as [v Hword].
    rewrite (mem_cast_id_int _ _ _ Hbyte).
    iApply (wp_cast_int _ _ v _ _ _ _ Hbyte Hword). iNext.
    iApply ("Hnext" with "[] [Hptr] (Hclose Hb)").
    - iPureIntro. rewrite -Hfirst. by eapply val_to_of_Z.
    - iExists ptr. by iFrame.
  Qed.

  Lemma wps_copy_view view new dec p data Err R a b r n c s :
    has_layout_loc c void* ->
    a ↦|void*| -∗ b ↦|it_layout i64| -∗ r ↦|it_layout i32| -∗ n ↦|it_layout i64| -∗
    c ↦ val_of_loc p -∗ s ↦|void*| -∗ copy_view view dec p data R -∗
    WPs Goto "#2" {{ copy_blocks view new dec a b r n c s,
      copy_stack a b r n c s (copy_result data Err R) }}.
  Proof.
    iIntros (Hc) "Ha Hb Hr Hn Hc Hs Hview". copy_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
    do 2 iApply @wp_value.
    iDestruct "Hn" as (saved Hsaved Hn) "Hn". iDestruct "Hs" as (old Hold Hs) "Hs".
    iPoseProof ("Hview" $! s n old saved with "[Hs] [Hn]") as "Hcall"; [by iFrame|by iFrame|].
    iApply (wp_wand with "Hcall"). iIntros (v) "(%Hv & Hn & %k & %ptr & Hs & Hloan)".
    iApply wps_if; first exact Hv. copy_jump. copy_jump. wps_bind.
    iApply (wp_copy_byte s old with "Hs Hloan"). iIntros (word Hword) "Hs Hdrop".
    iApply (wps_store _ _ _ (IntOp i32) with "Hr"); first exact (val_to_Z_length _ _ _ Hword).
    iIntros (Hr) "Hr". wps_bind.
    iApply (wp_call_pointer _ _ _ _ Hc with "Hc"). iIntros "Hc".
    iApply (wp_wand with "Hdrop"). iIntros (u) "HR".
    iApply wps_exprs. iApply step_fupd_intro; first done. iNext. wps_bind.
    iApply (wp_int_local _ _ _ _ _ Hr Hword with "Hr"). iIntros "Hr". iApply wps_return.
    iPoseProof (forget_pointer _ _ Hc with "Hc") as "Hc".
    iPoseProof (forget_int _ _ _ _ Hr Hword with "Hr") as "Hr".
    iPoseProof (number_layout with "Hn") as "Hn".
    iFrame "Ha Hb Hr Hn Hc Hs". iRight. by iFrame.
  Qed.

  Theorem wp_copy_first client view new dec src iv i data Err R :
    val_to_Z iv i64 = Some i ->
    fntbl_entry client (impl_client_copy_first view new dec) -∗
    WP call_index new src iv {{ copy_new view dec data Err R }} -∗
    WP call_index client src iv {{ copy_result data Err R }}.
  Proof.
    iIntros (Hi) "Hfn Hnew". iApply (wp_copy_frame _ _ _ _ _ _ _ _ Hi with "Hfn").
    iIntros (a b r n c s Ha Hb) "Ha Hb Hr Hn Hc Hs". copy_jump. wps_bind.
    iApply wp_call_bind. iApply @wp_value. simpl.
    iApply (wp_ptr_local _ _ _ Ha with "Ha"). iIntros "Ha".
    iApply (wp_int_local _ _ _ _ _ Hb Hi with "Hb"). iIntros "Hb".
    iPoseProof (forget_pointer _ _ Ha with "Ha") as "Ha".
    iPoseProof (forget_int _ _ _ _ Hb Hi with "Hb") as "Hb".
    iApply (wp_wand with "Hnew"). iIntros (v) "[[%Hv Herr]|(%p & %Hp & Htest & Hview)]".
    - have Hwidth : has_layout_val v void* by apply val_to_loc_length; eauto.
      have Hcast : mem_cast_id v PtrOp by intros st; rewrite /mem_cast /= Hv.
      iApply (wps_store _ _ _ PtrOp _ _ Hwidth with "Hc"). iIntros (Hc) "Hc".
      wps_bind. iApply (wp_deref with "Hc"); [by right|apply val_to_of_loc|done|done|].
      iNext. iIntros (st) "Hc". rewrite Hcast.
      iApply (wps_if_ptr with "[]"); [exact Hv|iApply wp_if_precond_null|].
      rewrite bool_decide_false; last by intros H; apply H.
      copy_jump. copy_jump. wps_bind.
      iApply (wp_neg_int _ _ (i2v (-1) i32) 1); [done|done|]. iNext. iApply wps_return.
      iFrame "Ha Hb Hr Hn Hs". iSplitL "Hc"; first by iExists v; iFrame.
      iLeft. by iFrame.
    - destruct Hp as [-> Hp].
      iApply (wps_store _ _ _ PtrOp with "Hc"); first apply val_of_loc_n_length.
      iIntros (Hc) "Hc". wps_bind. iApply (wp_ptr_local _ _ _ Hc with "Hc"). iIntros "Hc".
      iApply (wps_if_ptr with "Htest"); first apply val_to_of_loc.
      rewrite bool_decide_true; last done.
      by iApply (wps_copy_view with "Ha Hb Hr Hn Hc Hs Hview").
  Qed.
End Copy.
