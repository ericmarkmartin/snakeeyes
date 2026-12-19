From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CAPI Require Import Unary.
From SnakeEyes.CPython Require Import Payload ReserveCells IntegerCell UnicodeJoinSource UnicodeLocalRead
  UnicodeASCIIFrame UnicodeASCIICursor UnicodeASCIIRight UnicodeASCIILeft
  UnicodeASCIIExit UnicodeASCIIPair UnicodeASCIIStep.

Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope list_scope.

Section Scan.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  (* The two residual sequences shorten together, after comparing
     equal nonzero elements. The index is strictly below the signed
     Python length on each back edge, even for a very long C string. *)
  Lemma wps_uca_loop e a b f p x s q β bs xs ys i Φ :
    character_count s ∈ i64 ->
    uca_cursor s xs i -> uca_cursor bs ys i -> byte0 ∉ ys ->
    reads_size (uj_source p x) (call_ptr (uca_length e) p) (character_count s) -∗
    unicode_indexed (uca_read e) p x (s ++ [0]) (uj_source p x ∗ uca_end p x) -∗
    pointer_word a p -∗ uca_side f p x -∗ f "chr" ↦|it_layout u32| -∗
    uj_source p x -∗ uca_end p x -∗ uca_right b (f "i") q β bs i -∗
    (∀ j, pointer_word a p -∗ uca_side f p x -∗ f "chr" ↦|it_layout u32| -∗
      uj_source p x -∗ uca_end p x -∗ uca_right b (f "i") q β bs j -∗
      Φ (i2v (compare_wide_ascii xs (byte_val <$> ys)) i32)) -∗
    WPs Goto "#14" {{ uca_blocks e a b f, Φ }}.
  Proof.
    intros Hn. revert ys i.
    induction xs as [xs IH] using (well_founded_induction (well_founded_ltof _ (@length Z))).
    intros ys i Hxs Hys Hclean. have [Hi Hremaining] := uca_count _ _ _ Hxs.
    have Hleft := uca_index _ _ _ 0 Hxs. have Hright := uca_index _ _ _ byte0 Hys.
    iIntros "#Hlength #Hread Ha Hside Hc Hs Hend HR Hnext".
    iApply (wps_uca_visit _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hleft Hright
      with "Hread Hside Hc Hs Hend HR").
    iIntros "Hside Hc Hs Hend HR".
    destruct (uca_continue (uca_head 0 xs) (byte_val (uca_head byte0 ys))) eqn:Hgo; last first.
    { iApply (wps_uca_exit _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hi Hright with "Hlength Ha Hs Hc HR").
      iIntros "Ha Hs Hc HR". iEval (rewrite (uca_exit s xs ys i Hxs Hclean Hgo)) in "Hnext".
      iApply ("Hnext" with "Ha Hside [Hc] Hs Hend HR"). by iApply forget_integer. }
    apply andb_true_iff in Hgo as [Hc Hy].
    apply bool_decide_eq_true_1 in Hc. apply bool_decide_eq_true_1 in Hy.
    destruct xs as [|c xs]; first done. destruct ys as [|y ys]; first done.
    cbn [uca_head] in Hc, Hy, Hright.
    iApply (wps_uca_pair _ _ _ _ _ _ _ _ _ _ _ Hi Hright with "Hc HR").
    iIntros "Hc HR". iDestruct (forget_integer with "Hc") as "Hc".
    cbn [uca_head]. destruct (bool_decide (c ≠ byte_val y)) eqn:Hdiff.
    - apply bool_decide_eq_true_1 in Hdiff.
      iEval (rewrite fmap_cons (uca_different _ _ _ _ Hc Hdiff)) in "Hnext".
      by iApply ("Hnext" with "Ha Hside Hc Hs Hend HR").
    - apply bool_decide_eq_false_1 in Hdiff. have Heq : c = byte_val y by lia.
      iEval (rewrite fmap_cons Heq (uca_same _ _ _ Hy)) in "Hnext".
      iDestruct "HR" as "(Hb & Hi & Hstr)".
      have Hlt : i < character_count s by rewrite /character_count length_cons in Hremaining;
        rewrite /character_count; lia.
      iApply (wps_uca_increment _ _ _ _ _ _ _ Hlt Hn with "Hi"). iIntros "Hi".
      apply not_elem_of_cons in Hclean as [_ Hclean].
      iApply (IH xs ltac:(rewrite /ltof length_cons; lia) ys (i+1) (uca_advance _ _ _ _ Hxs) (uca_advance _ _ _ _ Hys) Hclean
        with "Hlength Hread Ha Hside Hc Hs Hend [$Hb $Hi $Hstr] Hnext").
  Qed.
End Scan.
