From caesium Require Import proofmode.
From SnakeEyes.Runtime Require Import Text.
From SnakeEyes.CPython Require Import IntegerCell ASCIIMask UnicodeJoinSource UnicodeLocalRead
  UnicodeUTF8EqualCode UnicodeEqualFrame UnicodeEqualEncoding UnicodeEqualMatch UnicodeEqualRange
  UnicodeEqualSelect UnicodeEqualPiece UnicodeEqualIteration.

Local Open Scope string_scope.
Local Open Scope Z_scope.

Section Loop.
  Context `{!refinedcG Σ}.
  Implicit Types (f : var_name -> loc) (Φ : val -> iProp Σ).

  (* pos indexes Python code points, j indexes the candidate bytes.
     One iteration advances pos by one and j by the UTF-8 width. *)
  Lemma wps_ue_loop e a b c f p x s q β bs tail pos j Φ :
    valid_text s -> character_count s ∈ i64 ->
    drop pos s = tail -> (pos ≤ length s)%nat -> ue_range bs j ->
    unicode_indexed (ue_read e) p x s (uj_source p x) -∗
    fntbl_entry (ue_surrogate e) impl_Py_UNICODE_IS_SURROGATE -∗
    integer_field (f "len") i64 (character_count s) -∗ ue_side f p x -∗
    integer_field (f "i") i64 (Z.of_nat pos) -∗ f "ch" ↦|it_layout u32| -∗
    ue_span (f "s") (f "ends") q β bs j -∗ uj_source p x -∗
    (f "len" ↦|it_layout i64| -∗ ue_loop_slots f -∗ uj_source p x -∗ q ↦{β} scan_bytes bs -∗
      Φ (i2v (equal_utf8 tail (ue_rest bs j)) i32)) -∗
    WPs Goto "#4" {{ ue_blocks e a b c f, Φ }}.
  Proof.
    intros Hvalid Hn. induction tail as [|ch tail IH] in pos, j |- *;
      intros Htail Hpos Hr;
      iIntros "#Hread #Hfn Hn Hside Hi Hch Hspan Hs Hnext";
      iApply (wps_ue_more with "Hi Hn"); iIntros "Hi Hn".
    - have Heq : pos = length s.
      { apply (f_equal (@length Z)) in Htail. rewrite length_drop /= in Htail. lia. }
      rewrite decide_False; last by rewrite /character_count Heq; lia.
      iApply (wps_ue_finish _ _ _ _ _ _ _ _ _ _ Hr with "Hspan"). iIntros "Hspan".
      iDestruct (ue_free_loop with "Hside Hi Hch Hspan") as "[Hslots Hraw]".
      iApply ("Hnext" with "[Hn] Hslots Hs Hraw"). by iApply forget_integer.
    - have Hlookup : s !! pos = Some ch by rewrite -{1}(Nat.add_0_r pos) -lookup_drop Htail.
      have Hlt : Z.of_nat pos < character_count s by apply lookup_lt_Some in Hlookup;
        rewrite /character_count; lia.
      have Hch : codepoint ch by eapply Forall_lookup_1; [exact Hvalid|exact Hlookup].
      rewrite decide_True //.
      iApply (wps_ue_visit _ _ _ _ _ _ _ _ _ _ _ Hlookup with "Hread Hside Hi Hch Hs").
      iIntros "Hside Hi Hch Hs".
      iApply (wps_ue_piece _ _ _ _ _ _ _ _ _ _ _ Hch Hr with "Hfn [$Hch $Hspan]").
      destruct (ue_failure _ _ _) eqn:Hfailure; iIntros "[Hch Hspan]";
        iPoseProof (forget_integer with "Hch") as "Hch".
      + rewrite (ue_stop _ _ _ Hch Hfailure).
        iDestruct (ue_free_loop with "Hside Hi Hch Hspan") as "[Hslots Hraw]".
        iApply ("Hnext" with "[Hn] Hslots Hs Hraw"). by iApply forget_integer.
      + iApply (wps_ue_again _ _ _ _ _ _ _ _ Hlt Hn with "Hi"). iIntros "Hi".
        have Htail' : drop (S pos) s = tail by rewrite -Nat.add_1_r -drop_drop Htail.
        have Hpos' : (S pos ≤ length s)%nat by apply lookup_lt_Some in Hlookup.
        have Hr' : ue_range bs (j + ue_count (ue_form ch)).
        { apply ue_match_space in Hfailure.
          rewrite /ue_rest length_drop length_fmap in Hfailure.
          destruct Hr as [[Hn' Hbound] Hsize]. split; [split; lia|done]. }
        rewrite (ue_continue _ _ _ Hch Hfailure) /ue_rest drop_drop.
        iEval (rewrite Z.add_1_r -Nat2Z.inj_succ) in "Hi".
        by iApply (IH _ _ Htail' Hpos' Hr' with "Hread Hfn Hn Hside Hi Hch Hspan Hs Hnext").
  Qed.
End Loop.
