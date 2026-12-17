From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import IntegerCell UnicodeTailFrame UnicodeTailRoute
  UnicodeTailPoints UnicodeTailRange UnicodeTailLoad UnicodeTailRead
  UnicodeTailEndpoints UnicodeTailStep.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.
  Implicit Types (P : iProp Σ).

  Lemma ut_loop_result f p q x y i j dir off last k P v n :
    val_to_Z v i32 = Some n ->
    ut_args f p q i j dir -∗ ut_sides f p q x y -∗ ut_indices f off last -∗
    integer_field (ut_index f) i64 k -∗ P -∗ ut_answer f P n v.
  Proof.
    iIntros (Hv) "Hargs Hsides Hindices Hk HP".
    iDestruct (forget_integer with "Hk") as "Hk".
    iDestruct (ut_discard _ _ _ _ _ _ _ with "[$Hsides $Hindices $Hk]") as "Hlocals".
    rewrite /ut_answer. iApply (ut_finish with "Hargs Hlocals"). by iFrame.
  Qed.

  (* The prefix below k agrees, and the final unit has already been
     checked. A mismatch here is sufficient even if later bytes agree. *)
  Lemma wps_ut_loop e f p q x y s t i j dir off k P :
    character_count s ≤ max_int i64 -> ut_window s t off -> ut_last_seen s t off ->
    1 ≤ k -> ut_seen s t off k ->
    ut_readable e p x s P -∗ ut_readable e q y t P -∗
    ut_args f p q i j dir -∗ ut_sides f p q x y -∗
    ut_indices f off (character_count t - 1) -∗ integer_field (ut_index f) i64 k -∗ P -∗
    WPs Goto "#10" {{ ut_blocks e f, ut_answer f P (ut_test s t off) }}.
  Proof.
    intros Hmax Hwin Hlast.
    remember (Z.to_nat (character_count t - 1 - k)) as n eqn:Hn.
    revert k Hn. induction n as [n IH] using lt_wf_ind. intros k Hn Hk Hseen.
    iIntros "#Hx #Hy Hargs Hsides [Ho Hlast] Hk HP".
    iApply (wps_ut_guard with "Hk Hlast"). iIntros "Hk Hlast".
    destruct (bool_decide (k < character_count t - 1)) eqn:Hmore.
    - apply bool_decide_eq_true_1 in Hmore.
      have Hb : 0 ≤ k < character_count t by lia.
      have [a [b [Ha Hb']]] := ut_points _ _ _ _ Hwin Hb.
      iApply (wps_ut_different _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hmax Hwin Hb Ha Hb'
        with "Hx Hy Hsides [$Ho $Hk] HP"). iIntros "Hsides [Ho Hk] HP".
      destruct (bool_decide (a ≠ b)) eqn:Htest.
      + apply bool_decide_eq_true_1 in Htest.
        rewrite (ut_different _ _ _ _ _ _ Hwin Hb Ha Hb' Htest).
        ut_jump. iApply wps_return.
        by iApply (ut_loop_result with "Hargs Hsides [$Ho $Hlast] Hk HP").
      + apply bool_decide_eq_false_1 in Htest. have Hab : b = a by lia. subst b.
        have Hnext := ut_extend _ _ _ _ _ Hseen Ha Hb'.
        have Hfit : k+1 ∈ i64.
        { destruct Hwin. change (-2^63 ≤ k+1 ≤ max_int i64). lia. }
        iApply (wps_ut_next _ _ _ _ Hfit with "Hk"). iIntros "Hk".
        by iApply (IH (Z.to_nat (character_count t - 1 - (k+1))) ltac:(lia)
          (k+1) eq_refl ltac:(lia) Hnext with "Hx Hy Hargs Hsides [$Ho $Hlast] Hk HP").
    - apply bool_decide_eq_false_1 in Hmore.
      rewrite (ut_seen_test _ _ _ Hwin (ut_complete _ _ _ _ Hlast Hseen ltac:(lia))).
      ut_jump. iApply wps_return.
      by iApply (ut_loop_result with "Hargs Hsides [$Ho $Hlast] Hk HP").
  Qed.

  Lemma wps_ut_mixed e f p q x y s t i j dir off P :
    character_count s ≤ max_int i64 -> ut_window s t off ->
    ut_seen s t off 1 -> ut_last_seen s t off ->
    ut_readable e p x s P -∗ ut_readable e q y t P -∗
    ut_args f p q i j dir -∗ ut_prepared f p q x y off (character_count t - 1) -∗ P -∗
    WPs Goto "#9" {{ ut_blocks e f, ut_answer f P (ut_test s t off) }}.
  Proof.
    iIntros (Hmax Hwin Hfirst Hlast) "Hx Hy Hargs (Hsides & Hindices & Hk) HP".
    ut_jump. iApply (wps_set_cast with "Hk"); [done|done|]. iIntros "Hk".
    by iApply (wps_ut_loop e f p q x y s t i j dir off 1 P Hmax Hwin Hlast ltac:(lia) Hfirst
      with "Hx Hy Hargs Hsides Hindices Hk HP").
  Qed.
End Loop.
