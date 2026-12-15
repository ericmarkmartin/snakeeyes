From iris.bi Require Import fractional.
From caesium Require Import proofmode.
From SnakeEyes.CPython Require Import Increment Immortal.

Local Open Scope Z_scope.

(* The same object header is viewed as two uint32_t words by Py_INCREF
   and one signed Py_ssize_t by Py_DECREF. Decode the existing bytes
   directly, without assuming that a cast changes their provenance. *)
Lemma decode_append lo hi :
  val_to_Z_go (lo ++ hi) =
    (a ← val_to_Z_go lo; b ← val_to_Z_go hi;
     Some (a + byte_modulus ^ Z.of_nat (length lo) * b)).
Proof.
  induction lo as [|x lo IH].
  - simpl. destruct (val_to_Z_go hi); [|done]. simpl. f_equal. lia.
  - destruct x; try done.
    cbn [app val_to_Z_go]. rewrite IH length_cons Nat2Z.inj_succ Z.pow_succ_r; last lia.
    destruct (val_to_Z_go lo), (val_to_Z_go hi); try done.
    cbn [mbind option_bind]. f_equal. ring.
Qed.

Lemma low_decode lo n :
  val_to_Z lo u32 = Some n <->
    length lo = 4%nat /\ val_to_Z_go lo = Some n.
Proof.
  rewrite /val_to_Z. change (bytes_per_int u32) with 4%nat.
  case_bool_decide.
  - destruct (val_to_Z_go lo); simpl; naive_solver.
  - naive_solver.
Qed.

Lemma join_words lo hi n :
  val_to_Z lo u32 = Some n -> val_to_Z hi u32 = Some 0 ->
  val_to_Z (lo ++ hi) ssize_t = Some n.
Proof.
  intros Hlo Hhi. have Hrange : 0 <= n <= 4294967295 by apply (val_to_Z_in_range lo u32).
  apply low_decode in Hlo as [Hl Ha]. apply low_decode in Hhi as [Hh Hb].
  rewrite /val_to_Z length_app Hl Hh bool_decide_true; last done.
  rewrite decode_append Ha Hb. cbn [mbind option_bind]. rewrite Z.mul_0_r Z.add_0_r /=.
  rewrite bool_decide_false; first done. change (~ (9223372036854775808 <= n)). lia.
Qed.

Lemma split_words v n :
  n ∈ u32 -> val_to_Z v ssize_t = Some n ->
  ∃ lo hi, v = (lo ++ hi)%list /\ val_to_Z lo u32 = Some n /\ val_to_Z hi u32 = Some 0.
Proof.
  intros Hrange Hv. change (0 <= n <= 4294967295) in Hrange.
  have Hlen : length v = 8%nat by exact (val_to_Z_length _ _ _ Hv).
  set lo := take 4 v. set hi := drop 4 v.
  have Hl : length lo = 4%nat by rewrite /lo length_take Hlen.
  have Hh : length hi = 4%nat by rewrite /hi length_drop Hlen.
  have Hsplit : v = (lo ++ hi)%list by rewrite /lo /hi take_drop.
  exists lo, hi. split; first done. rewrite !low_decode.
  rewrite /val_to_Z Hlen bool_decide_true in Hv; last done.
  rewrite Hsplit decode_append Hl in Hv.
  destruct (val_to_Z_go lo) as [a|] eqn:Ha; last done.
  destruct (val_to_Z_go hi) as [b|] eqn:Hb; last done.
  have Ha' := val_to_Z_go_in_range _ _ Ha. have Hb' := val_to_Z_go_in_range _ _ Hb.
  rewrite Hl in Ha'. rewrite Hh in Hb'.
  change (0 <= a < 4294967296) in Ha'. change (0 <= b < 4294967296) in Hb'.
  cbn [mbind option_bind] in Hv.
  change ((if bool_decide (9223372036854775808 <= a + 4294967296 * b)
    then Some (a + 4294967296 * b - 18446744073709551616)
    else Some (a + 4294967296 * b)) = Some n) in Hv.
  case_bool_decide; inversion Hv; repeat split; try done; f_equal; lia.
Qed.

Section CountWord.
  Context `{!refinedcG Σ}.

  Definition upper_half p : iProp Σ :=
    (⌜has_layout_loc (full_word p) (it_layout ssize_t)⌝ ∗
      ∃ hi, ⌜val_to_Z hi u32 = Some 0⌝ ∗ (p +ₗ 4) ↦ hi)%I.

  Local Lemma match_shares p lo hi (q : Qp) :
    p ↦{q} lo -∗ (p +ₗ 4) ↦ hi -∗
    ∃ r, ⌜q = 1%Qp -> r = 1%Qp⌝ ∗ p ↦{r} lo ∗ (p +ₗ 4) ↦{r} hi ∗
      (∀ hi', ⌜length hi' = length hi⌝ -∗ (p +ₗ 4) ↦{r} hi' -∗ (p +ₗ 4) ↦ hi').
  Proof.
    iIntros "Hlo Hhi". destruct (Qp.lt_ge_cases q 1) as [Hlt|Hge].
    - apply Qp.lt_sum in Hlt as [s Hsum].
      iAssert ((p +ₗ 4) ↦{q} hi ∗ (p +ₗ 4) ↦{s} hi)%I with "[Hhi]" as "[Hhi Hrest]".
      { rewrite -(@fractional _ _ (heap_mapsto_fractional _ hi) q s) -Hsum. done. }
      iExists q. iFrame "Hlo Hhi". iSplit; first done.
      iIntros (hi' Hlen) "Hhi".
      iDestruct (heap_mapsto_agree _ _ _ _ _ Hlen with "Hhi Hrest") as %->.
      rewrite Hsum (@fractional _ _ (heap_mapsto_fractional _ hi) q s). by iFrame.
    - iAssert (p ↦ lo)%I with "[Hlo]" as "Hlo".
      { apply Qp.le_lteq in Hge as [Hlt|<-]; last done.
        apply Qp.lt_sum in Hlt as [s ->]. iDestruct "Hlo" as "[$ _]". }
      iExists 1%Qp. iFrame "Hlo Hhi". iSplit; first done. by iIntros (hi' _) "$".
  Qed.

  Lemma join_count p n :
    low_count p n -∗ upper_half p -∗
    ∃ q, ⌜n = max_int u32 \/ q = 1%Qp⌝ ∗ full_count p n q ∗
      (∀ m, ⌜m ∈ u32⌝ -∗ ⌜n = max_int u32 -> m = n⌝ -∗
        full_count p m q -∗ low_count p m ∗ upper_half p).
  Proof.
    have Hlow : low_word p = p by rewrite /low_word offset_loc_0 /GetMemberLoc /= shift_loc_0.
    have Hfull : full_word p = p by rewrite /full_word /GetMemberLoc /= shift_loc_0.
    iIntros "(#Hbounds & %Hlayout & Hlo) [%Halign Hhi]".
    iDestruct "Hlo" as (lo q [Hlo Hq]) "Hlo". iDestruct "Hhi" as (hi Hhi) "Hhi".
    rewrite Hlow. iDestruct (match_shares with "Hlo Hhi") as (r Hr) "(Hlo & Hhi & Hclose)".
    iExists r. iSplit; first by iPureIntro; naive_solver.
    iSplitL "Hlo Hhi".
    - iSplit; first done. iSplit; first done. iExists (lo ++ hi)%list.
      iSplit; first by iPureIntro; apply join_words.
      rewrite Hfull heap_mapsto_app (val_to_Z_length _ _ _ Hlo). by iFrame.
    - iIntros (m Hm Hsat) "(_ & _ & Hword)". iDestruct "Hword" as (v Hv) "Hword".
      destruct (split_words _ _ Hm Hv) as (lo' & hi' & -> & Hlo' & Hhi').
      rewrite Hfull heap_mapsto_app (val_to_Z_length _ _ _ Hlo').
      iDestruct "Hword" as "[Hlo Hhi]". iSplitL "Hlo".
      + iSplit; first done. iSplit; first done. iExists lo', r.
        rewrite Hlow. iFrame. iPureIntro. naive_solver.
      + iSplit; first done. iExists hi'. iSplit; first done.
        iApply ("Hclose" with "[] Hhi"). iPureIntro.
        by rewrite (val_to_Z_length _ _ _ Hhi') (val_to_Z_length _ _ _ Hhi).
  Qed.
End CountWord.
